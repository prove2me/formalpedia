-- Prove2me | Definitions.hex_cf.hex_63.Def_GRHReadableT174
-- name    : GRHReadableT174
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:54:50.404364+00:00
-- url     : https://prove2.me/theorems/cf63a6a9-b5dc-5abc-a4fc-eaf2dcba5624
-- title:
--   Definitions bundle GRHReadableT174 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 76 declarations of that development: 9 definitions, 1 instance and 66 theorems. The definitions and types are `GRHReadable.New.Data.invariantTraceChar`, `GRHReadable.New.Grading.gradeZeroRows`, `GRHReadable.New.Rows.frameTorus`, `GRHReadable.New.Seesaw.flipScale`, `GRHReadable.New.Seesaw.gluedTranslate`, `GRHReadable.New.Seesaw.kroneckerOne`, `GRHReadable.New.Seesaw.neighbourScale`, `GRHReadable.New.Seesaw.vanishingAbove`, `GRHReadable.New.Space.Splitting.iFin`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.SiegelWeil.Tower.FiniteTateIntegral`, `Lib.SiegelWeil.Tower.LargeSideConstantTerm`, `New.Determinant.AuxiliaryForms.PathData`, `New.Determinant.Exchange.ExplicitMatching`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.RealVectors`, `New.Determinant.Exchange.RemovingPlanes`, `New.Determinant.Exchange.TheoremForPartners`, `New.OneLift.ComparisonOperator.ExchangeData`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.UpperBound.Seesaw.AdmissibleEvaluation`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.GoodDatum`, `New.UpperBound.Seesaw.NeighbourLattice`, `New.UpperBound.Seesaw.NeighbourVacuum`.
--
--   **Imports.** It imports the bundles `GRHReadableT158`, `GRHReadableT159`, `GRHReadableT162`, `GRHReadableT163`, `GRHReadableT164` and `GRHReadableT165` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT182`, `GRHReadableT183`, `GRHReadableT184`, `GRHReadableT197` and `GRHReadableT198`; the proofs of `GRHReadable_New_Filling_IsFillingData_enorm_normDensity_le_mul_lintegral_normFiberMeasure` and `GRHReadable_New_Filling_IsFillingData_massIntegral_pi_mul_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_1b.hex_4f.Def_GRHReadableT162
import Definitions.hex_39.hex_ff.Def_GRHReadableT163
import Definitions.hex_01.hex_9b.Def_GRHReadableT164
import Definitions.hex_53.hex_a2.Def_GRHReadableT165

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FiniteTateIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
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

/-- For a split tame character `𝔠` of `[U(1)]` over the CM field `E`, with character
`ν = 𝔠.character` and ramified set `S = 𝔠.ramifiedPlaces`, this gives a recursion for every natural
`z`. The value `lValueProdInt 𝔠 (z + 1)`, written `L_*(z + 1)`, equals `L♯(z + 1)² · L_*(z)`. Here
`L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` is `lSharp 𝔠 z`, and `L_*` is extended to all
integers by `L_*(-e) = L_*(e)⁻¹`. -/
theorem lValueProdInt_succ (z : ℕ) :
    lValueProdInt 𝔠 (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 z := by
  rw [← Int.natCast_succ, lValueProdInt_natCast, lValueProdInt_natCast, lValueProd_succ]

/-! ### Tate's integral at the finite places -/

/-! ### Unfolding over the idele classes -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LargeSideConstantTerm
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-! ### Tate's integral on the line -/

attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable [IsBaseAdapted X]

/-! ### The cone kernel and the unfolded integral -/

section
attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
  (g : G E s) (β : Bool)

/-- The cone kernel at a triple `p = (h, k, a)` (so `h = p.1`, `k = p.2.1`, `a = p.2.2`) is
`ν̃(a) |a| ^ x` times the kernel on the real line term at `a` of `k v`, where `ν̃` is the base
change of `ν = 𝔠.character`. Only the real component `k.val.1` of `k` acts on `v`. -/
theorem coneKernel_eq (x : ℝ) (p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
    coneKernel 𝔠 A X σ v y g β x p =
      stdKernelForm 𝔠 W V σ y g p.1 (lineTermReal A X β p.2.2
          (realPairWeil (targetWeight n' μ) 0 (1, p.2.1.val.1) v)) *
        𝔠.character.baseChange.val (realIdele p.2.2) * (ideleAbs (realIdele p.2.2) ^ x : ℝ) := by
  have h_char : (𝔠.character.baseChange.val (realIdele p.2.2) : ℂ) =
      ∏ w : InfinitePlace E, (p.2.2.val w / ‖p.2.2.val w‖) ^ (2 * μ w) :=
    𝔠.hasWeight.baseChange_apply_inf p.2.2
  rw [coneKernel, coneIntegrand, map_smul, h_char, smul_eq_mul]
  ring

/-- For a Schwartz vector `v` and an exponent `x > 0` the cone kernel is integrable over `[U(V)]`
and the cone. -/
theorem integrable_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    Integrable (coneKernel 𝔠 A X σ v y g β x) (V.quotMeasure.prod (haar.prod haar)) := by
  unfold coneKernel
  simp only [stdKernelForm_apply]
  exact integrable_theta_cone A X σ (rankTwist 𝔠.character⁻¹ n) β hx hv y g

/-- For a Schwartz vector and `x > 0` the integral of the cone kernel is the theta integral of
`(W, V)` at the cone integral, the integral of the cone integrand. -/
theorem integral_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar) =
      thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β x v p ∂haar.prod haar)
        (stdRowDatum σ 𝔠.semilocalChar y) g := by
  rw [integral_prod _ (integrable_coneKernel A X y g β hv hx), ← integral_stdKernelForm]
  exact integral_congr_ae (.of_forall fun h ↦ (stdKernelForm 𝔠 W V σ y g h).integral_comp_comm
    (integrable_coneIntegrand A X μ β hx hv).1)

/-- For a Schwartz vector the integral of the cone kernel is continuous in the exponent `x` on every
interval `[1, x₁]`. -/
theorem continuousOn_integral_coneKernel (hv : IsSchwartzVector v) {x₁ : ℝ} (hx₁ : 1 ≤ x₁) :
    ContinuousOn
      (fun x : ℝ ↦ ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar))
      (Icc 1 x₁) := by
  -- In `x` the integral is a Mellin transform that converges at both ends of the interval.
  have h_int {x : ℝ} (hx : 0 < x) :
      Integrable (coneKernel 𝔠 A X σ v y g β x) (V.quotMeasure.prod (haar.prod haar)) :=
    integrable_coneKernel A X y g β hv hx
  simp only [funext (coneKernel_eq A X y g β _)] at h_int ⊢
  obtain ⟨-, h_cont, -⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
    (continuous_ideleAbs_realIdele.measurable.comp measurable_snd.snd)
    (h_int one_pos).hasFiniteIntegral (h_int (one_pos.trans_le hx₁))
  exact h_cont

end
section
attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} {y : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
  {g : G E s} {f : 𝒮 (W'.hom V')} {κ : Bool → ℂ} {c : (𝔸f E)ˣ}

/-- Let the datum `f` factor along the line (`LineValueFactors`) for the split tame character `𝔠`,
and let the translation by `c` remove the uniformiser from the finite factor. Then one term of
Tate's integrand at the idele `α K`, with `K = c⁻¹ α₀` and `α₀ = scaleIdele E`, is the cone kernel
at the real part of `α` times a function of its finite part. -/
theorem baseChange_mul_lineValue_eq_coneKernel_mul (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (β : Bool) (x : ℝ) (α : (𝔸 E)ˣ) (h : G E t) (k : maxCompact E t') :
    let K : (𝔸 E)ˣ := shiftIdele c
    𝔠.character.baseChange.val (α * K) * lineValue 𝔠.character A X f g β (α * K : (𝔸 E)ˣ) h k *
        (ideleAbs (α * K) ^ x : ℝ) =
      coneKernel 𝔠 A X σ v y g β x (h, k, (ideleParts E α).1) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          finTateIntegrand 𝔠 x (ideleParts E α).2) := by
  intro K
  obtain ⟨⟨α₁, α₂⟩, rfl⟩ := (ideleParts E).symm.surjective α
  have h_parts : (ideleParts E).symm (α₁, α₂) = realIdele α₁ * finIdeleIncl α₂ := by
    simpa using (realIdele_mul_finIdeleIncl_ideleParts ((ideleParts E).symm (α₁, α₂))).symm
  have h_value :
      lineValue 𝔠.character A X f g β (realIdele α₁ * finIdeleIncl α₂ * K : (𝔸 E)ˣ) h k =
        κ β * lineFinFactor 𝔠 1 α₂ * stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α₁
          (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v)) := by
    simpa [K, hc, ← mul_assoc] using h_factor β (α₁, α₂ * c⁻¹) h k
  have h_char : (𝔠.character.baseChange.val (realIdele α₁ * finIdeleIncl α₂ * K) : ℂ) =
      𝔠.character.baseChange.val (realIdele α₁) * 𝔠.character.baseChange.finPart α₂ *
        𝔠.character.baseChange.val K := by
    simp [HeckeChar.finPart]
  have h_abs : ideleAbs (realIdele α₁ * finIdeleIncl α₂ * K) ^ x =
      ideleAbs (realIdele α₁) ^ x * finIdeleAbs α₂ ^ x * ideleAbs K ^ x := by
    rw [map_mul, mul_rpow ideleAbs_pos.le ideleAbs_pos.le, map_mul,
      mul_rpow ideleAbs_pos.le ideleAbs_pos.le]
    rfl
  rw [ContinuousMulEquiv.apply_symm_apply, h_parts, h_value, h_char, h_abs, coneKernel_eq,
    finTateIntegrand]
  push_cast
  ring

/-- Let `𝔠 : SplitTameChar E μ` be a split tame character and `v` a real datum. Let the datum `f`
factor along the line with constants `κ` (`LineValueFactors`), let the translation by `c` remove the
uniformiser from the finite factor, let `rk W` be even, let all Fock moments of `v` be finite and
let `ρ` be a Haar measure on the finite ideles such that Haar measure on the ideles, read in
`poissonVariable E β` (`a` or `ā⁻¹`) and split by `ideleParts`, is `haar.prod ρ`. Then for `x > 1`
Tate's integral at `x` (for `β = true`) or at `1 - x` (for `β = false`) converges, and it is the
integral of the cone kernel times `L^S(x, ν)` and explicit factors, for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
theorem integral_zetaIntegrand_of_one_lt [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {x : ℝ} (hx : 1 < x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    Integrable (zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x))) (zetaMeasure V t') ∧
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
        (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
          coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
          (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
            (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by
  intro K
  obtain ⟨h_tate_int, h_tate⟩ : Integrable (finTateIntegrand 𝔠 x) ρ ∧
      ∫ a, finTateIntegrand 𝔠 x a ∂ρ = 𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real
        (idelesUnitOff (K := E) ∅) :=
    integral_finTateIntegrand 𝔠 ρ hx
  rw [← h_tate, ← integral_const_mul]
  -- It remains to see that each term of the sum over `Eˣ` is a function of the archimedean part
  -- times a function of the finite part.
  refine integral_ideleClass_tsum hρ
    (integrable_coneKernel A X y g β hv (one_pos.trans hx)) (h_tate_int.const_mul _)
    (poissonVariable E β u * K⁻¹) fun a h k ↦ ?_
  rw [zetaIntegrand_eq_tsum A X hn fun β ↦ lineValue_zero_of_factor A X h_factor β h k]
  refine tsum_congr fun ξ ↦ ?_
  have h_idele : principalAdeleUnit ξ * poissonVariable E β (a * u) =
      principalAdeleUnit ξ * poissonVariable E β a * (poissonVariable E β u * K⁻¹) * K := by
    simp [mul_assoc]
  simpa only [h_idele] using baseChange_mul_lineValue_eq_coneKernel_mul A X h_factor hc β x _ h k

/-- The formula of `integral_zetaIntegrand_of_one_lt` for Tate's integral of the split tame
character `𝔠 : SplitTameChar E μ` in terms of the cone kernel holds for all `x ≥ 1`, under the same
hypotheses, if Tate's integral is continuous in its exponent: both sides are then continuous up to
`1`. -/
theorem integral_zetaIntegrand_of_one_le [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    (h_cont : Continuous fun x : ℝ ↦
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u x p ∂zetaMeasure V t')
    {x : ℝ} (hx : 1 ≤ x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
      zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
      (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by
  intro K
  -- Both sides, `tate` and `rhs`, are continuous on `[1, x + 1]` and agree on `(1, x + 1]`.
  let tate : ℝ → ℂ := fun x ↦
    ∫ p, zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t'
  let rhs (x : ℝ) : ℂ :=
    (∫ p, coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
      (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
        (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅)))
  have h_pow : Continuous fun x : ℝ ↦ ((ideleAbs K ^ x : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const_rpow ideleAbs_pos.ne')
  have h_L : ContinuousOn (𝔠.character.L 𝔠.ramifiedPlaces) (Icc 1 (x + 1)) :=
    (continuousOn_L 𝔠).mono Icc_subset_Ici_self
  have h_right : ContinuousOn rhs (Icc 1 (x + 1)) :=
    (continuousOn_integral_coneKernel A X y g β hv (by linarith)).mul
      ((continuous_const.mul h_pow).continuousOn.mul (h_L.mul_const _))
  have h_left : Continuous tate :=
    h_cont.comp (by cases β <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop)
  have h_eq : EqOn tate rhs (Ioc 1 (x + 1)) := fun x' hx' ↦
    (integral_zetaIntegrand_of_one_lt A X h_factor hc hn hv u hρ hx'.1).2
  exact h_eq.of_subset_closure h_left.continuousOn h_right Ioc_subset_Icc_self
    (closure_Ioc (by linarith)).ge ⟨hx, by linarith⟩

end

/-! ### Analytic continuation and the constant term -/

variable [Fintype b] [DecidableEq b]

/-- Let `E` be a CM field, let `W`, `V`, `W'`, `V'` be hermitian spaces with frames indexed by `n`,
`r`, `n'`, `r'` and signs `s`, `t`, `s'`, `t'`, let `A` and `X` split a plane off `W'` and `V'`, and
let `σ : b ⊕ r ≃ n` and `σ' : b ⊕ r' ≃ n'` list the rows of the standard data. For a split tame
character `𝔠 : SplitTameChar E μ` write `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. Let
`rk W = card n` be even and `e = rk V - rk W / 2`. For a Schwartz vector `v` (all Fock moments are
finite), an integral `b × n` matrix `y` over the completions at `S`, and a Levi point `(u, g)` with
`u = 1` or `rk V = rk W`, there is a function `𝒵`, analytic on the real line (in the proof a
multiple of Tate's integral), such that the constant term along `A` at `(u, g)` of the theta
integral of `(W', V')` on the plane datum of `v`, `y` is `𝒵(e + 1)`. Moreover, for `x ≥ 1`,
`𝒵(x) = ε |α₀| ^ x ∏_{w ∈ S} q_w ^ (x - 1/2) L^S(x, ν) I`, where `I` is the theta integral of
`(W, V)` at `g` of the datum with real part the cone integral of `v` (the integral of
`coneIntegrand` with exponent `x`) and with `stdRowDatum σ 𝔠.semilocalChar y` at `S`. The value
`𝒵(1 - x)` has the same form, with the cone integral on the other side of Poisson's formula
(`β = false`). Here `O` is the ring of integers of the product of the completions at `S`,
`α₀ = scaleIdele E`, and the modulus `C β` of the constant `ε β` of the side `β` does not depend on
the character. -/
theorem exists_zetaIntegral (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) :
    ∃ C : Bool → ℝ, (∀ β : Bool, 0 < C β) ∧ ∀ 𝔠 : SplitTameChar E μ, ∃ ε : Bool → ℂ,
      (∀ β : Bool, ‖ε β‖ = C β) ∧
      ∀ v : PairFock E s' t', IsSchwartzVector v → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          ∃ 𝒵 : ℝ → ℂ, AnalyticOnNhd ℝ 𝒵 univ ∧
            planeConstantTerm 𝔠 V' A σ' v y u g = 𝒵 ((card r - card n / 2 : ℤ) + 1) ∧
            ∀ (β : Bool) (x : ℝ), 1 ≤ x → 𝒵 (cond β x (1 - x)) =
              ε β * (ideleAbs (scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
                (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
                𝔠.character.L 𝔠.ramifiedPlaces x *
                thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
                  coneIntegrand A X μ β x v p ∂haar.prod haar)
                  (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Unfold the constant term to `𝒵(e + 1)`. The datum factors along the line, so for `x > 1` the
  -- sum over `Eˣ` unfolds to a product; by continuity the value is the same at `x = 1`.
  obtain ⟨cUnfold, h_cUnfold, h_unfold⟩ := exists_planeConstantTerm_eq_integral A X σ' hn
  obtain ⟨lineConst, h_lineConst⟩ := exists_lineValue_eq A X σ' σ μ
  choose ρ hρ_haar hρ using exists_haar_ideleParts E
  let vol (β : Bool) : ℝ := (ρ β).real (idelesUnitOff (K := E) ∅)
  have h_vol (β : Bool) : 0 < vol β := measureReal_idelesUnitOff_empty_pos (ρ β)
  refine ⟨fun β ↦ |cUnfold| * ‖(lineConst β).val‖ * vol β, fun β ↦ ?_, fun 𝔠 ↦ ?_⟩
  · exact mul_pos (mul_pos (abs_pos.2 h_cUnfold) (norm_pos_iff.2 (lineConst β).ne_zero)) (h_vol β)
  obtain ⟨γ, hγ, hγ_factor⟩ : ∃ γ : ℂ, ‖γ‖ ^ 2 = (∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ))⁻¹ ∧
      ∀ (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)), IsIntMatrix O y → ∀ g :
        G E s,
        LineValueFactors 𝔠 A X σ v y g (planeDatum 𝔠 A σ' v y) fun β ↦ lineConst β * γ :=
    h_lineConst 𝔠
  obtain ⟨c, hc_abs, hc⟩ : ∃ c : (𝔸f E)ˣ, finIdeleAbs c⁻¹ = ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ∧
      ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c) :=
    exists_lineFinFactor_uniformizer_eq 𝔠
  let K : (𝔸 E)ˣ := shiftIdele c
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ)
  have hQ : 0 < Q := Finset.prod_pos fun w _ ↦ by simp [FinPlace.q_bounds]
  -- The Gauss sum `γ` has modulus `Q ^ (-1/2)`, and `|K| = Q |α₀|`.
  refine ⟨fun β ↦ cUnfold * lineConst β * vol β * (γ * √Q) * 𝔠.character.baseChange.val K, fun β ↦
    ?_,
    fun v hv y hy u g hu ↦ ?_⟩
  · have h_norm : ‖γ‖ * √Q = 1 := by
      rw [← sqrt_sq (norm_nonneg γ), hγ, ← sqrt_mul (by positivity), inv_mul_cancel₀ hQ.ne',
        Real.sqrt_one]
    simp [abs_of_pos (h_vol β), abs_of_nonneg (sqrt_nonneg Q), h_norm, Circle.norm_coe]
  have h_factor : LineValueFactors 𝔠 A X σ v y g (planeDatum 𝔠 A σ' v y)
      fun β ↦ lineConst β * γ := hγ_factor v y hy g
  let f : 𝒮 (W'.hom V') := planeDatum 𝔠 A σ' v y
  have h_conv (β : Bool) (x : ℝ) (hx : 1 < x) :
      Integrable (zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x))) (zetaMeasure V t') :=
    (integral_zetaIntegrand_of_one_lt A X h_factor hc hn hv u (hρ β) hx).1
  obtain ⟨h_int, h_analytic⟩ :=
    analyticOnNhd_integral_zetaIntegrand A X (h_conv true) (h_conv false)
  refine ⟨fun x ↦ cUnfold * ∫ p, zetaIntegrand 𝔠.character A X f g u x p ∂zetaMeasure V t',
    analyticOnNhd_const.mul h_analytic, h_unfold 𝔠 hv y g hu (h_int _), fun β x hx ↦ ?_⟩
  have h_value : ∫ p, zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
      (∫ p, coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
        (lineConst β * γ * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          (𝔠.character.L 𝔠.ramifiedPlaces x * vol β)) :=
    integral_zetaIntegrand_of_one_le A X h_factor hc hn hv u (hρ β)
      (continuousOn_univ.1 h_analytic.continuousOn) hx
  have h_abs : ideleAbs K ^ x =
      √Q * (ideleAbs (scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)) := by
    have hK : ideleAbs K = Q * ideleAbs (scaleIdele E) := by
      rw [map_mul, show ideleAbs (finIdeleIncl c⁻¹) = Q from hc_abs]
    rw [hK, mul_rpow hQ.le ideleAbs_pos.le, finsetProd_rpow _ _ fun w _ ↦ by simp, sqrt_eq_rpow,
      rpow_sub hQ]
    field
  beta_reduce
  rw [h_value, integral_coneKernel A X y g β hv (one_pos.trans_le hx), h_abs]
  push_cast
  ring

/-- Let `rk W = card n` be even, `e = rk V - rk W / 2`, and let `e + 1` be `z + 1` (for `β = true`)
or `1 - (z + 1)` (for `β = false`). There are `C > 0`, independent of `𝔠`, and `γ` with
`|γ| = C L♯(z + 1)`, where `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`) for
`ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. Then for a Schwartz vector `v'`, integral `y`, and
`u = 1` or `rk V = rk W`, the constant term along `A` at `(u, g)` of the theta integral of
`(W', V')` on `planeDatum` is `γ` times the theta integral of `(W, V)` on the datum with
`stdRowDatum σ 𝔠.semilocalChar y` at `S` and real part the cone integral of side `β` of `v'`, which
integrates `coneIntegrand` with exponent `z + 1` over `k` in the maximal compact subgroup of `U(V')`
and the archimedean ideles. -/
theorem exists_planeConstantTerm_eq_thetaLarge (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) (β : Bool) {z : ℕ}
    (hz : ((card r - card n / 2 : ℤ) + 1 : ℝ) = cond β (z + 1 : ℝ) (1 - (z + 1))) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
            coneIntegrand A X μ β (z + 1) v' p ∂haar.prod haar)
            (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Take `x = z + 1` in the formula for Tate's integral.
  obtain ⟨modulus, h_modulus, h_zeta⟩ := exists_zetaIntegral A X σ' σ hn μ
  have h_scale : 0 < ideleAbs (scaleIdele E) ^ (z + 1 : ℝ) := rpow_pos_of_pos ideleAbs_pos _
  refine ⟨modulus β * ideleAbs (scaleIdele E) ^ (z + 1 : ℝ), mul_pos (h_modulus β) h_scale,
    fun 𝔠 ↦ ?_⟩
  obtain ⟨coeff, h_coeff, h_coeff_zeta⟩ := h_zeta 𝔠
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ ((z : ℝ) + 1 - 1 / 2)
  refine ⟨coeff β * (ideleAbs (scaleIdele E) ^ (z + 1 : ℝ) * Q : ℝ) * 𝔠.character.L 𝔠.ramifiedPlaces
    (z + 1), ?_,
    fun v hv y hy u g hu ↦ ?_⟩
  · rw [norm_mul, norm_mul, h_coeff, norm_real, norm_of_nonneg (by positivity), lSharp]
    ring
  · obtain ⟨𝒵, -, h_term, h_zeta_eq⟩ := h_coeff_zeta v hv y hy u g hu
    rw [h_term, hz, h_zeta_eq β (z + 1) (by simp)]

/-- One plane: let `z = rk V - rk W / 2 ≥ 0`, with `rk W = card n` even. For a Schwartz vector `v'`
and integral `y`, the constant term along `A` of the theta integral of `(W', V')` is `γ` times the
theta integral of `(W, V)` on `cone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`. The
cone is the real Tate integral of `v'` with exponent `z + 1` over the vectors `k⁻¹ x a`, with `x`
spanning the isotropic line `X.k`. Here `|γ| = C L♯(z + 1)` with
`L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`) for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`, and `C > 0` does not depend on the character. This holds at the points
`(1, g)` of the Levi subgroup, and at all its points `(u, g)` if `rk V = rk W`. -/
theorem exists_planeConstantTerm_eq_thetaLarge_cone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = z) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (cone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by
  simpa only [cone] using
    exists_planeConstantTerm_eq_thetaLarge A X σ' σ hn μ true (z := z) (by simp [hz])

/-- One plane for `rk V - rk W / 2 = -z - 1 < 0`, with `rk W = card n` even: for a Schwartz vector
`v'` and integral `y`, at `u = 1` (the case `rk V = rk W` cannot occur here), the constant term
along `A` of the theta integral of `(W', V')` is `γ` times the theta integral of `(W, V)` on
`dualCone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`. The cone integral is a real Tate
integral over the isotropic cone of `V'`, and `dualCone` is this integral on the other side of
Poisson's formula. Here `|γ| = C L♯(z + 1)` with `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)`
(`lSharp`) for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`, and `C > 0` does not depend on `𝔠`. As
Poisson's formula is applied before the integral is evaluated, only values of `L` at points `≥ 1`
occur, and the functional equation of `L` is not needed. -/
theorem exists_planeConstantTerm_eq_thetaLarge_dualCone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = -(z + 1)) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (dualCone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by
  simpa only [dualCone] using
    exists_planeConstantTerm_eq_thetaLarge A X σ' σ hn μ false (z := z) (by simp [hz])

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

/-! ## Determinant count and character exponent at each infinite place -/

namespace New.Data

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`New.Data.signsW` and whose doubled parameter is `New.Data.paramW`; here `1 ≤ j ≤ m`.
-/

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- Let `ϑ` be a twist: a character of `U(1)(𝔸)` of weight `0` whose tame part, a family of
characters of the residue fields, is non-trivial exactly on the finite set of places `ϑ.Q`. Let
`c ≠ 0` and let `D.twistModulus ϑ c` be the `c`-th power of the product of the chosen places
`D.IsChosen` times the product of the places in `ϑ.Q`. Let `ν` be a character of `U(1)(𝔸)`, trivial
on rational points, of weight `γ` and tame part `ψ * ϑ.tamePart`, where `ψ` is non-trivial exactly
at the chosen places. Then `ν` is tame for this modulus: its tame part is non-trivial exactly at the
places dividing it. -/
lemma isTameFor_of_hasWeight {c : ℕ} [NeZero c] {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (ϑ : D.Twist) (hν : AutChar.HasWeight ν γ (ψ * ϑ.tamePart))
    (hψ : ∀ w : FinPlace D.E, ψ w ≠ 1 ↔ D.IsChosen w) :
    Exchange.IsTameFor (D.twistModulus ϑ c) ν γ
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (ψ * ϑ.tamePart)) := by
  refine ⟨nonempty_modulus_places, ψ * ϑ.tamePart, hν, fun w ↦ ?_, rfl⟩
  -- `ψ` is non-trivial exactly at the chosen places, `ϑ.tamePart` exactly on `ϑ.Q`; these two sets
  -- are disjoint and their union is the support of the modulus.
  have ne_one_iff : ϑ.tamePart w ≠ 1 ↔ w ∈ ϑ.Q := by grind [Twist, TameChar]
  have not_chosen (hw : w ∈ ϑ.Q) : ¬D.IsChosen w := by
    grind [IsChosen, → normQ_mem_and_notMem_of_mem_Q]
  grind [places_twistModulus, Pi.mul_def]

/-- Let `j : D.LiftIndex`, that is `1 ≤ j ≤ m`, let `c ≠ 0` and let `ϑ` be a twist, ramified exactly
on the set of places `ϑ.Q`. The modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places times the product of the places in `ϑ.Q`. The character `twistedChiMPow ϑ j` =
χ^j·ϑ, with χ = `D.chiM` of tame part ω = `D.chiMLocal`, has weight 0 and ramifies exactly at the
places dividing this modulus, with the character ∏_w ω_w^j ϑ_w of the residue ring. -/
lemma isTameFor_twistedChiMPow {c : ℕ} [NeZero c] (j : D.LiftIndex) (ϑ : D.Twist) :
    Exchange.IsTameFor (D.twistModulus ϑ c) (twistedChiMPow ϑ j) 0
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (D.liftTamePart ϑ j)) := by
  -- the tame part is `D.chiMLocal ^ j * ϑ.tamePart`, and `D.chiMLocal ^ j` is non-trivial exactly
  -- at the chosen places
  have h_weight := twistedChiMPow_hasWeight ϑ j
  unfold liftTamePart at h_weight ⊢
  exact isTameFor_of_hasWeight ϑ h_weight
    (chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))

end TwistTameness

end New.Data

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

section GridModuli

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

/-- The exponent `D.triangleExponent z` is nonzero in both grids. -/
instance instNeZeroTriangleExponent (z : Bool) : NeZero (D.triangleExponent z) := by
  cases z <;> infer_instance

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Fintype _root_.Prod _root_.GRHReadable.New.SemilocalField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} (W₁ : Space E n s) (D : X.Splitting W₁ b)
  (V : Space E a t)

section StandardDatum

variable {P : Finset (FinPlace E)} {A : Set (FinPlace E)} {π : 𝔸f E →+* LocProd P}
  [Nontrivial (LocProd P)] [IsBaseAdapted D] {Φ : Matrix a m (LocProd P) → ℂ}
  {Ω : Set (Matrix a m (LocProd P))} {v : PairFock E r t} {χ : MulChar (LocProd P) ℂ} {ε : ℂ}
  {N : Matrix (b ⊕ n) a (LocProd P)}

/-- Let `π` read the components at the places `A` (`ReadsAt`), with O the integral elements of its
target, let (K I L) be the local frame `adaptedFrame hπ D`, let `v` be a Schwartz vector, and let
`Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N))`, for a number `ε`, a character `χ` and a fixed matrix `N`, be
Schwartz–Bruhat with support in a set `Ω`. Suppose that the signs `t'` represent, at the real
places, the Gram matrix of every `x` with non-zero real slice of `v`, but do not represent `T`. Then
the Fourier coefficient at `j • T` of the theta integral of `v ⊗ Φ` vanishes at
`D.radicalElement c z * D.levi (q, g)`. Here `j` is the purely imaginary element of the Weil data,
and `centreCoeff T F p` is the mean of ψ(tr TM) F(z(M) p) over adelic matrices M modulo rational
ones, with z(M) in the centre of the unipotent radical. -/
lemma centreCoeff_thetaIntegral_localDatum_eq_zero (hπ : ReadsAt A π) (β γ : AutChar E)
    (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) {t' : b → ℤˣ} {T : Matrix b b E} (hT : ¬RepresentedBy t' (T.map toAdele))
    (h_slice : SlicesVanishOutside D V t' v) :
    D.centreCoeff ((j : E) • T) (thetaIntegral X V β γ (localDatum X V v Φ hπ))
      (D.radicalElement c z * D.levi (q, g)) = 0 := by
  -- The coefficient is a sum over the `x` with Gram matrix `T`, and each term is zero.
  set f : 𝒮 (X.hom V) := localDatum X V v Φ hπ with hf
  set p : G E r := D.radicalElement c z * D.levi (q, g) with hp
  have h_int : D.HasIntegrableTerms V β γ f p :=
    hasIntegrableTerms_localDatum_of_eq_stdDatum W₁ D V hπ β γ hΦ hΦ_std hv c z q g
  have h_sum : D.centreCoeff ((j : E) • T) (thetaIntegral X V β γ f) p =
      ∑' x : {x : Matrix a b E | xᴴ * V.J * x = T},
        ∫ k : G E t, D.thetaTerm V β γ f p x.val k ∂V.quotMeasure := by
    unfold thetaIntegral
    simpa using D.centreCoeff_integral_eq_tsum h_int continuous_const T
  suffices h_terms : ∀ (x : {x : Matrix a b E | xᴴ * V.J * x = T}) (k : G E t),
      D.thetaTerm V β γ f p x.val k = 0 by simp [h_sum, h_terms]
  rintro ⟨x, hx⟩ k
  -- write `q = scaleIdele E • q'` and put `Y = x' q'`, with `x'` the standard coordinates of `x`
  obtain ⟨q', hq'⟩ : ∃ q' : GL b (𝔸 E), scaleIdele E • q' = q := MulAction.surjective _ q
  let Y : Matrix a b (𝔸 E) := V.x⁻¹.val * x.map toAdele * q'.val
  have hY : V.x⁻¹.val * x.map toAdele * q.val = scaleIdele E • Y := by
    subst hq'
    exact Matrix.mul_smul ..
  -- the Gram matrix of `k⁻¹ Y` is congruent to `T` by `q'`, so the real slice there is zero
  have h_gram : (k⁻¹.adeleMatrix * Y)ᴴ * stdForm E t * (k⁻¹.adeleMatrix * Y) =
      q'.valᴴ * T.map toAdele * q'.val := by
    rw [gram_mul, G.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, gram_mul,
      gram_at_point_eq_map, hx]
  have h_zero : realSlice D V (k⁻¹.adeleMatrix * Y) v = 0 :=
    by_contra fun h_ne ↦ hT (.of_conjTranspose_mul_mul q'
      (by simpa only [h_gram] using h_slice _ h_ne))
  -- the term is a multiple of `thetaOnRealData` at that slice
  have hβ : β = β / upsilonU1 ^ card b * upsilonU1 ^ card b := (div_mul_cancel β _).symm
  rw [hf, hp, thetaTerm_localDatum_of_eq_stdDatum W₁ D V hπ γ hΦ hΦ_std hβ c z g rfl hY k, h_zero,
    map_zero, mul_zero, mul_zero, mul_zero]

end StandardDatum

open scoped _root_.Classical in
/-- Let D be an adapted splitting of X (signs r, indices m) over W₁ with isotropic frame of size b,
and V a space with signs t and rank a; `G E r`, `G E t` are their adelic unitary groups and
`PairFock E r t` the space of real data of the pair. Let π : 𝔸_f → `LocProd P` read the components
at the places A, with O the integral elements, let (K I L) be the local frame of D and χ a
multiplicative character of `LocProd P`. Let v be a Schwartz vector and let
Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N)), with a number ε and a fixed matrix N, be Schwartz–Bruhat with
support in a set Ω; here χ⁻¹ is `invOnUnits χ`, zero off the units of O. Put β' = β υ^b
(υ = `upsilonU1`), f = v ⊗ Φ and p = `D.radicalElement c z * D.levi (q, g)`; β', γ are the two
characters of the Weil representation of (X, V), and β, γ those left for (W₁, V).
(a) The terms of the theta kernel of f at p are integrable over [U(V)]; (b) with x' the standard
coordinates of x and x' q = `scaleIdele E` • Y, the term of x at k is ψ(½ tr(z xᴴJx)) χ_V(det q)⁻¹
|det q|^(a/2), χ_V = `γ.spaceChar a`, times `vacuumFactor` or 0 (as y, the finite part of k⁻¹Y, is
or is not integral), times the theta functional `thetaOnRealData` of (W₁, V) for the slice of Φ at y
with vacuum elsewhere (`namedVector`), evaluated at the real slice of v at k⁻¹Y; (c) if all x with
non-zero real slice have Gram matrix represented by the signs t' at the real places
(`SlicesVanishOutside`), and T is not, then the Fourier coefficient at `j • T` of the theta integral
of f vanishes at p (`j` is the purely imaginary element of the Weil data). -/
lemma thetaTerm_eq_and_centreCoeff_eq_zero {P : Finset (FinPlace E)} {A : Set (FinPlace E)}
    {π : 𝔸f E →+* LocProd P} [Nontrivial (LocProd P)] (hπ : ReadsAt A π) [IsBaseAdapted D]
    {Φ : Matrix a m (LocProd P) → ℂ} {Ω : Set (Matrix a m (LocProd P))} {v : PairFock E r t}
    {β β' : AutChar E} (γ : AutChar E) (χ : MulChar (LocProd P) ℂ) (ε : ℂ)
    (N : Matrix (b ⊕ n) a (LocProd P)) (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hv : IsSchwartzVector v) (hβ' : β' = β * upsilonU1 ^ card b)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s) :
    let f : 𝒮 (X.hom V) := localDatum X V v Φ hπ
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    -- (a)
    (D.HasIntegrableTerms V β' γ f p ∧
      -- (b)
      ∀ (x : Matrix a b E) (x' Y : Matrix a b (𝔸 E)),
        V.x⁻¹.val * x.map toAdele = x' → x' * q.val = scaleIdele E • Y → ∀ k : G E t,
        let y : Matrix a b (𝔸f E) := (k⁻¹.adeleMatrix * Y).map Prod.snd
        D.thetaTerm V β' γ f p x k =
          stdAddChar E (toAdele 2⁻¹ * (z * (xᴴ * V.J * x).map toAdele).trace) *
            (((γ.spaceChar (card a)).val q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card a *
              ((if IsIntMatrix (Ô E) y then (vacuumFactor (isAdapted_homSource D V)).val else 0) *
                thetaOnRealData W₁ V β γ
                  (namedVector W₁ V (fun y' : Matrix a n (LocProd P) ↦ if IsIntMatrix O y'
                    then ε * invOnUnits χ (fromCols (y.map π) y' * N).det else 0) hπ)
                  (x' * cᴴ * stdForm E s) (g, k) (realSlice D V (k⁻¹.adeleMatrix * Y) v)))) ∧
    -- (c)
    ∀ (t' : b → ℤˣ) (T : Matrix b b E), ¬RepresentedBy t' (T.map toAdele) →
      SlicesVanishOutside D V t' v →
      D.centreCoeff ((j : E) • T) (thetaIntegral X V β' γ f) p = 0 := by
  exact ⟨⟨hasIntegrableTerms_localDatum_of_eq_stdDatum W₁ D V hπ β' γ hΦ hΦ_std hv c z q g,
      fun x x' Y hx hY ↦ thetaTerm_localDatum_of_eq_stdDatum W₁ D V hπ γ hΦ hΦ_std hβ' c z g hx hY⟩,
    fun t' T ↦ centreCoeff_thetaIntegral_localDatum_eq_zero W₁ D V hπ β' γ hΦ hΦ_std hv c z q g⟩

/-!
## A product formula for the theta functional on real data
-/

end New.Exchange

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

/-- Equal ranks: let `W₁` have even rank and let the adapted splitting `D₁` split a hyperbolic plane
off `W₁`. For a tame character `𝔠`, the theta integral `thetaLarge` with both spaces equal to `W₁`,
on a real Schwartz vector `v` and the datum `χ⁻¹ ∘ det` at the ramified places
(`stdColDatum 𝔠.semilocalChar 1`), is constant on `U(W₁)`. -/
theorem thetaLarge_eq_apply_one_of_even_rank [IsBaseAdapted D₁] {v : PairFock E s s}
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (g : G E s) :
    thetaLarge W₁ W₁ 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = thetaLarge W₁ W₁ 𝔠 v
      (stdColDatum 𝔠.semilocalChar 1) 1 := by
  -- The theta integral `F` is automorphic and right invariant at `𝔠.ramifiedPlaces` and under
  -- `stdLevel` off `𝔠.ramifiedPlaces`. Its constant term along `D₁` at `D₁.levi (u, x)` does not
  -- depend on `u`, so it is constant by `IsAutFunction.apply_eq_apply_one`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, card a = 2 * d := ⟨card a / 2, by grind [D₁.card_eq]⟩
  let σ : Empty ⊕ n ≃ n := .emptySum Empty n
  -- the constant term at `D₁.levi (u, x)` is a function `F₀` of `x` alone
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : G E t → ℂ, ∀ (u : (𝔸 E)ˣ) (x : G E t),
      planeConstantTerm 𝔠 W₁ D₁ σ v (0 : Matrix Empty a (LocProd 𝔠.ramifiedPlaces)) u x = F₀ x := by
    obtain ⟨C, -, h_plane⟩ :=
      exists_planeConstantTerm_eq_thetaLarge_cone D₁ D₁ σ (.emptySum Empty a) ⟨d, hd⟩ μ (z := d)
        (by omega)
    obtain ⟨γ, -, hγ⟩ := h_plane 𝔠
    exact ⟨_, fun u x ↦ hγ v hv 0 nofun u x (.inr rfl)⟩
  obtain ⟨M, 𝒟, h𝒟, h_diff⟩ :=
    exists_isEquivariantLift_eq_thetaLarge_sub_smul W₁ W₁ (stdSpace E Empty) 𝔠 σ hn hv
      Fock.isSchwartzVector_vacVector 0
  set F : G E s → ℂ := thetaLarge W₁ W₁ 𝔠 v (stdRowDatum σ 𝔠.semilocalChar 0) with hF
  obtain ⟨h_mem, h_val⟩ : stdColDatum 𝔠.semilocalChar 0 ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar 0) =
    F := by
    simpa using h_diff (.of_discrete _) (areMatched_stdRowDatum_stdColDatum (s := 0) σ nofun)
  -- At `𝔠.ramifiedPlaces`, matrices with no column are all equal, and the factor is `1`.
  have h_on (k : Gf E n) (hk : k ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    F (x * (1, k)) = F x := by
    obtain ⟨-, h_law⟩ := h𝒟.map_translate h_mem k hk
    simpa [h_val, fun y : Matrix n Empty (LocProd 𝔠.ramifiedPlaces) ↦
      Subsingleton.elim ((atPlaces 𝔠.ramifiedPlaces k).val * y) y] using h_law x
  have h_off : HasLevel F (stdLevel E n ⊓ Gf.trivialOn n 𝔠.ramifiedPlaces) := by
    simpa only [h_val] using h𝒟.invariant_off _ h_mem
  have h_aut : IsAutFunction W₁ F := by simpa only [h_val] using h𝒟.isAutFunction h_mem
  -- with no first block, the row datum of `F` is `stdColDatum 𝔠.semilocalChar 1` by definition
  change F g = F 1
  refine h_aut.apply_eq_apply_one D₁ 𝔠.nonempty h_on h_off (fun h_left ↦ ⟨F₀, fun u x ↦ ?_⟩) g
  -- If `F` is invariant under the radical, it equals its constant term.
  have h_scalar : GeneralLinearGroup.scalar Unit u.det = u := by ext : 2; simp
  simp [← hF₀ u.det x, planeConstantTerm, ← hF, h_left, h_scalar]

open scoped _root_.Classical in
/-- Let `D` split `X` as `W₁`, of even rank `n`, plus a hyperbolic space, let `lFrame` be the
L-block of the dual frame at the ramified places of `𝔠`, and let
`p = radicalElement c z * levi (q, g)` with `q = scaleIdele • V'.x * Y`, where the finite part of
`Y` times some `k ∈ GL_b(Ô E)` (`intGL`) is in the unitary group `U 1` of the form `1`. Let
`IsPeriodIdentity` hold: at every real point, the integral over `[U W₁]` (for `quotMeasure`) of the
theta functional of the moved slice of `v` is the weight `ρ` times the period `I₀`, divided by
`ν(ζ / ζ̄) |ζ| ^ (n / 2)` for the infinite part `ζ` of a determinant, times that of the slice of
`v'`; here `ν = 𝔠.character`. Let the row datum of `lFrame` be `ε` times the standard datum of the
frame. For a point `(gInf, u)` of `U (V' ⊕ W₁)` there is `k'` in `U V' × U W₁` such that the term at
`(1; 0)` of the large theta kernel at `p`, integrated over the translates of `k' (gInf, u)` by
`U V' × [U W₁]`, equals `ρ gInf * (κ₀ ε ν(d₀ / d̄₀) I₀)` times the integral over `U V'` of the term
at `1` of the small theta kernel; it is zero if no block diagonal translate `blockSumOne u₀ * u`
lies in `stdLevel`. The constants `d₀` and `κ₀` depend only on the spaces and `D`. -/
lemma exists_integral_thetaTerm_eq_of_periods {σ' : b ⊕ b ⊕ n ≃ m} {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} {ρ : GInf E (t' ⊕ᵥ s) → ℝ} {I₀ ε : ℂ} (hn : 2 ∣ card n)
    (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀)
    (h_std : stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL =
      (adaptedFrame 𝔠.readsAt D).stdDatum fun x :
        Matrix (b ⊕ n) (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        ε * invOnUnits 𝔠.semilocalChar x.det)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1)
    (gInf : GInf E (t' ⊕ᵥ s)) (u : Gf E (b ⊕ n)) :
    let p : G E r := D.radicalElement c z * D.levi (scaleIdele E • V'.x * Y, g)
    let lFrame : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
    let d₀ : (𝔸 E)ˣ := (scaleIdele E • V'.x).det
    let κ₀ : ℂ := vacuumFactor (isAdapted_homSource D (V'.sum W₁)) /
      vacuumFactor (isAdapted_homSource D V') * √(ideleAbs d₀) ^ card n
    ∃ k' : G E t' × G E s,
      ∫ y : G E t', ∫ y' : G E s,
          D.thetaTerm (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
            (localDatum X (V'.sum W₁) v (stdRowDatum σ' 𝔠.semilocalChar lFrame) 𝔠.readsAt) p
              (fromRows 1 0)
            (G.sum (y, y') * (G.sum k' * (gInf, u))) ∂W₁.quotMeasure =
        (if ∃ u₀ : Gf E b × Gf E n, U.blockSumOne u₀ * u ∈ stdLevel E (b ⊕ n) then (ρ gInf : ℂ)
          else 0) * (κ₀ * ε * 𝔠.character.baseChange.val d₀ * I₀ *
            ∫ y : G E t', D.thetaTerm V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
              (localDatum X V' v' (fun w : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
                stdColDatum 𝔠.semilocalChar lFrame wᵀ)
                𝔠.readsAt.star) p 1 y) := by
  intro p lFrame d₀ κ₀
  obtain ⟨N, hN⟩ := hn
  have h_lFrame : IsIntMatrix O lFrame :=
    (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  split_ifs with hu
  swap
  · -- If `u` is not in `(U V' × U W₁) * stdLevel`, no lattice condition holds and all terms vanish.
    use 1
    simp only [p, lFrame, map_one, one_mul, thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ rfl,
      ite_eq_right fun h_int ↦ hu (exists_blockSumOne_mul_mem_stdLevel hk hY h_int), zero_mul,
      mul_zero, integral_zero]
  -- Otherwise translate by `(δ₁, δ₂)` at infinity and `(u₁, u₂)` at the finite places; compare at
  -- each `y ∈ U V'`.
  obtain ⟨⟨δ₁, δ₂⟩, h_identity⟩ := h_period gInf
  obtain ⟨⟨u₁, u₂⟩, hu₀⟩ := hu
  let k' : G E t' × G E s := ((δ₁.1, u₁), (δ₂.1, u₂))
  use k'
  simp_rw [← integral_const_mul]
  congr with y
  -- `x` is the finite part of `B = y⁻¹ Y`
  let B : GL b (𝔸 E) := y⁻¹.toUnitary * Y
  let x : GL b (𝔸f E) := y.2⁻¹ * Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  -- The standard datum is fixed by `stdLevel`, so the finite part of the translate drops out.
  let w : G E (t' ⊕ᵥ s) := ((G.sum (δ₁, δ₂)).1 * gInf, 1)
  have h_translate (y' : G E s) : G.sum (y, y') * (G.sum k' * (gInf, u)) =
      G.sum (y, y') * w * (1, U.blockSumOne (u₁, u₂) * u) := by
    simp [w, k', G.sum]
  have h_fin_small : (y⁻¹.adeleMatrix * Y.val).map Prod.snd = x.val :=
    map_snd_adeleMatrix_inv_mul y Y.val
  have h_fin_large (y' : G E s) : ((G.sum (y, y') * w)⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd = fromRows x.val 0 := by
    rw [map_snd_adeleMatrix_inv_mul]
    simp [w, G.sum, U.sum, x, blockGL, fromRows_map, fromBlocks_mul_fromRows]
  have h_int_iff : IsIntMatrix (Ô E) (fromRows x.val (0 : Matrix n b (𝔸f E))) ↔
      IsIntMatrix (Ô E) x.val := by simp [IsIntMatrix]
  simp_rw [h_translate, thetaTerm_stdRowDatum_mul_of_mem_stdLevel X D _ 𝔠 σ' h_lFrame hu₀, p,
    lFrame,
    fun y' : G E s ↦ thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ (h_fin_large y'),
    thetaTerm_stdColDatum_eq X D V' 𝔠 v' c z g Y y h_fin_small, h_int_iff, integral_const_mul]
  -- Both terms vanish unless `x` is integral, and then `det x` is a unit.
  split_ifs with hx
  on_goal 2 => ring
  have det_unit : x.det ∈ idelesUnitOff ∅ :=
    det_mem_idelesUnitOff_of_mul_mem hk hx (by simp [x, mul_assoc, mul_mem, hY])
  -- The finite slices are multiples of the vector in `h_identity` and of the vacuum.
  rw [namedVector_det_fromCols_eq_boxProd V' 𝔠 ε hx, namedVector_det_star_eq_vacElem V' 𝔠 x,
    rankTwist_eq_mul_of_splitting D]
  -- Bring the integrand over `[U W₁]` into the form of `h_identity`: the real point `w` acts
  -- through the real slice.
  have h_slice (y' : G E s) : (G.sum (y, y') * w)⁻¹.adeleMatrix * fromRows (m₂ := n) Y.val 0 =
      w⁻¹.adeleMatrix * fromRows (m₂ := n) B.val 0 := adeleMatrix_inv_sum_mul_mul_fromRows ..
  simp_rw [h_slice, w, thetaOnRealData_mul_real, thetaOnRealData_smul, fromRows_mul,
    Matrix.zero_mul, integral_const_mul]
  rw [h_identity B]
  -- Compare the scalars: `det B = det Y / det y` splits into an infinite and a finite factor;
  -- `det y` is unitary and `det x` is a unit of `Ô E`, so both have absolute value `1`.
  have det_inf : realIdele (infiniteDet B) = B.det * (finIdeleIncl x.det)⁻¹ := eq_mul_inv_of_mul_eq
    (det_eq_realIdele_mul_finIdeleIncl (Matrix.map_mul (f := RingHom.snd _ _))).symm
  have det_y : y.toUnitary.val.det = Unitary.toUnits y.det := Units.ext rfl
  have abs_inf : ideleAbs (realIdele (infiniteDet B)) = ideleAbs Y.det := by
    rw [det_inf]
    simp [B, det_y, ideleAbs_eq_one_of_mem_unitary, ideleAbs_finIdeleIncl_eq_one det_unit]
  -- on a unit `ζ` of `Ô E`, `χ⁻¹ (ζ̄) = χ⁻¹ (ζ) * ν (ζ / ζ̄)`
  have cut_star : invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.det) *
    𝔠.character.baseChange.finPart x.det =
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star x.det)) :=
    eq_of_div_eq_one (𝔠.invOnUnits_mul_finPart_div_star_eq_one det_unit)
  -- the two functionals of `(W₁, V')` differ by the factor `ν (det y) ^ 2`
  have h_twist (β : AutChar E) (f : 𝒮 (W₁.hom V')) (c' : Matrix b n (𝔸 E)) (φ : PairFock E s t') :
      thetaOnRealData W₁ V' (rankTwist 𝔠.character n) β f c' (g, y) φ =
        (𝔠.character.val y.det : ℂ) ^ 2 * thetaOnRealData W₁ V' (rankTwist 𝔠.character⁻¹ n) β f c'
          (g, y) φ := by
    simp [thetaOnRealData, rankTwist, pairWeil, sq, mul_assoc]
  rw [abs_inf, det_inf, ← cut_star, h_twist]
  simp [HeckeChar.finPart, rankTwist, AutChar.spaceChar, AutChar.baseChange_toUnits, det_y, κ₀, hN,
    B, G.adeleMatrix, Matrix.mul_assoc]
  field (disch := simp)

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, let `𝔠` be a tame character, let `v` be a
Schwartz vector in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)`, and take the row datum
`stdRowDatum` of the L-block of the dual frame of `D` at the ramified places of `𝔠`. At the point
`radicalElement c z * levi (q, g)` of the parabolic subgroup, (a) the terms of the large theta
kernel, that of `(X, V' ⊕ W₁)`, are integrable, and (b) the Fourier coefficient of `thetaLarge` at
`j • T`, with `j` the purely imaginary element of the Weil data, vanishes under two conditions: `T`
is not of the form `yᴴ diag(t') y` at some infinite place (`¬RepresentedBy`), while the Gram matrix
of every `x` at which the real slice of `v` is non-zero has this form at all infinite places. -/
lemma hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero (σ' : b ⊕ b ⊕ n ≃ m)
    {v : PairFock E r (t' ⊕ᵥ s)} (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E))
    (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s) :
    let Φ : Matrix (b ⊕ n) m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
        (localDatum X (V'.sum W₁) v Φ 𝔠.readsAt) p ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        SlicesVanishOutside D (V'.sum W₁) t' v →
        D.centreCoeff ((j : E) • T) (thetaLarge X (V'.sum W₁) 𝔠 v Φ) p = 0 := by
  obtain ⟨ε, -, h_std⟩ := (adaptedFrame 𝔠.readsAt D).exists_stdRowDatum_eq_stdDatum
    (χ := 𝔠.semilocalChar) σ'
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D (V'.sum W₁) 𝔠.readsAt
    (rankTwist 𝔠.character⁻¹ m) 𝔠.semilocalChar ε 1 (stdRowDatum_mem σ' 𝔠.semilocalChar)
      (by simpa using h_std) hv
    (rankTwist_eq_mul_of_splitting (ν := 𝔠.character⁻¹) D) c z q g
  exact ⟨h_int, h_zero t'⟩

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, `V'` have rank `b` and signs `t'`, and `𝔠` be
a tame character. Let `v'` be a Schwartz vector in the real (Fock) data `PairFock` of `(X, V')` and
take the column datum `stdColDatum` for the L-block `l` of the dual frame of `D`, used at the
conjugates of the ramified places. At the point `radicalElement c z * levi (q, g)`, (a) the terms of
the small theta kernel, that of `(X, V')`, are integrable, and (b) the Fourier coefficient of
`thetaSmall` at `j • T`, with `j` the purely imaginary element of the Weil data, vanishes if the
signs `t'` do not represent `T` at the infinite places. -/
lemma hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero {v' : PairFock E r t'}
    (hv' : IsSchwartzVector v') (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) :
    let Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
        (localDatum X V' v' (fun y : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star) p
          ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        D.centreCoeff ((j : E) • T) (thetaSmall X V' 𝔠 v' Ψ) p = 0 := by
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D V' 𝔠.readsAt.star
    (upsilonU1 ^ card b) 𝔠.semilocalChar 1 (fromRows 1 0)
      (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
      (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL).transpose_mem_schwartzBruhat
    (stdColDatum_transpose_eq_stdDatum X D 𝔠) hv' (rankTwist_eq_mul_of_splitting D) c z q g
  -- the Gram matrix of any `x` in `V'` is represented by `t'`
  exact ⟨h_int, fun T hT ↦ h_zero t' T hT fun x _ w ↦ ⟨atRealPlace x w, gram_atRealPlace x w⟩⟩

/-- Let the adapted splitting `D` split `X` as `W₁`, of even rank, plus a hyperbolic space, and let
`σ' : b ⊕ b ⊕ n ≃ m` order the rows of a row datum. Let `v`, `v'` be Schwartz vectors in the real
(Fock) data `PairFock` of `(X, V' ⊕ W₁)`, `(X, V')` and let `ρ ≥ 0` be nonzero near `1`. The real
class of `V'` consists of the matrices of the form `yᴴ diag(t') y` at every infinite place
(`RepresentedBy t'`). Suppose that the real slices of `v` vanish at the points with Gram matrix
outside this class, or that `t' = -1` and the signs `s` contain a `1` with at most half of them
(`negCount`) equal to `-1`. Then there is `K > 0` such that, for every tame character `𝔠` of weight
`μ` (`SplitTameChar`), if `IsPeriodIdentity` holds with weight `ρ` and period `I₀`, there is a
number `C` with `‖C‖ = K * ‖I₀‖` and the following property. At the point
`radicalElement c z * levi (q, g)` the Fourier coefficient at `j • T` of `thetaLarge`, the theta
integral of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ'` of the frame
`(adaptedFrame 𝔠.readsAt D).dualL`, is `C` times that of `thetaSmall`, the one of `(X, V')` on `v'`
and the column datum `stdColDatum` of that frame, if `(T, q)` is a test pair for `V'`: (a) `T` is
the form of `V'` and `q` is `scaleIdele E` times a basis of a lattice that is self-dual for `T`, or
(b) `T` is invertible and outside the real class of `V'`. -/
lemma exists_centreCoeff_eq_mul_of_isPeriodIdentity {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0) (hv : IsSchwartzVector v)
    (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    ∃ K : ℝ, 0 < K ∧ ∀ (𝔠 : SplitTameChar E μ) (I₀ : ℂ), IsPeriodIdentity X D V' 𝔠 v v' ρ I₀ →
      ∃ C : ℂ, ‖C‖ = K * ‖I₀‖ ∧
      ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
          (g : G E s), IsSelfDualTestPair V' T q →
        D.centreCoeff ((j : E) • T)
            (thetaLarge X (V'.sum W₁) 𝔠 v
              (stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
            (D.radicalElement c z * D.levi (q, g)) =
          C * D.centreCoeff ((j : E) • T)
            (thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
            (D.radicalElement c z * D.levi (q, g)) := by
  -- In case (a) each coefficient is the integral of one term of the theta kernel. The integral for
  -- the large side is unfolded in stages through `U V' × U W₁`, with the weight `ρ`, and the inner
  -- integral is computed by `exists_integral_thetaTerm_eq_of_periods`.
  classical
  -- the weight `ρ`, cut off at the finite places
  let ρ' : G E (t' ⊕ᵥ s) → ℂ := fun g ↦
    if ∃ u₀ : U 1 × U 1, U.blockSumOne u₀ * g.2 ∈ stdLevel E (b ⊕ n) then ρ g.1 else 0
  have hρ'_nonneg (g : G E (t' ⊕ᵥ s)) : 0 ≤ (ρ' g).re := by
    simpa [ρ', apply_ite Complex.re] using ite_nonneg (hρ₀ g.1) le_rfl
  have hρ'_ne : ∀ᶠ g : G E (t' ⊕ᵥ s) in nhds 1, (ρ' g).re ≠ 0 := by
    refine (hρ_ne_near_one.prod_nhds (isOpen_stdLevel.mem_nhds (one_mem _))).mono
      fun g ⟨hg_inf, hg_fin⟩ ↦ ?_
    unfold ρ'
    rwa [ite_eq_left ⟨1, by rwa [map_one, one_mul]⟩]
  -- `R ≠ 0` is the constant of unfolding in stages for `ρ'`
  obtain ⟨R, hR, h_stages⟩ := exists_integral_stages_eq_mul W₁.Γ volume volume volume G.sum
    G.isClosedEmbedding_sum ρ' hρ'_nonneg hρ'_ne
  let d₀ : (𝔸 E)ˣ := (scaleIdele E • V'.x).det
  let κ₀ : ℂ := vacuumFactor (isAdapted_homSource D (V'.sum W₁)) /
    vacuumFactor (isAdapted_homSource D V') * √(ideleAbs d₀) ^ card n
  refine ⟨‖R * κ₀‖, norm_pos_iff.2 (mul_ne_zero hR (by simp [κ₀])), fun 𝔠 I₀ h_period ↦ ?_⟩
  -- up to a constant `ε` of norm `1`, the row datum is the standard datum of the local frame of `D`
  obtain ⟨ε, hε, h_std⟩ := (adaptedFrame 𝔠.readsAt D).exists_stdRowDatum_eq_stdDatum
    (χ := 𝔠.semilocalChar) σ'
  refine ⟨R * (κ₀ * ε * 𝔠.character.baseChange.val d₀ * I₀),
    by simp [hε, mul_assoc, Circle.norm_coe],
    fun T c z q g hT ↦ ?_⟩
  obtain ⟨int_large, zero_large⟩ :=
    hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero X D V' 𝔠 σ' hv c z q g
  obtain ⟨int_small, zero_small⟩ :=
    hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero X D V' 𝔠 hv' c z q g
  obtain ⟨Y, k, hk, rfl, hY, rfl⟩ | ⟨h_unit, h_real⟩ := hT
  · -- At `V'.J` each coefficient is the integral of one term: that of `fromRows 1 0`, whose
    -- stabiliser is `W₁.Γ`, and that of `1`, whose stabiliser is trivial.
    obtain ⟨inv_large, integrable_large, coeff_large⟩ :=
      D.centreCoeff_eq_integral_stabilizer int_large continuous_const (by simp)
        (by simpa only [gram_sum_fromRows_one_zero] using V'.isUnit_J)
        (mem_map_sum_iff_fixes_cols V')
    obtain ⟨-, -, coeff_small⟩ := D.centreCoeff_eq_integral_stabilizer int_small continuous_const
      (by simp) (x₀ := 1) (S := ⊥) (by simp) (by simp [eq_comm])
    simp only [mul_one, conjTranspose_one, one_mul, quotMeasure_bot, gram_sum_fromRows_one_zero]
      at inv_large integrable_large coeff_large coeff_small
    -- Unfold the integral over `W₁.Γ \ U (V' ⊕ W₁)` in stages through `U V' × U W₁`.
    have h_unfold := h_stages _ (by unfold Splitting.thetaTerm; fun_prop) inv_large
      integrable_large _ fun ⟨h, u⟩ ↦
        exists_integral_thetaTerm_eq_of_periods X D V' 𝔠 hn h_period h_std c z g hk hY h u
    rw [← coeff_small, ← mul_assoc R] at h_unfold
    exact coeff_large.trans h_unfold
  · -- Outside the real class both coefficients vanish: for the large side either by the support
    -- of the slices or, when `t' = -1`, by the signs (`centreCoeff_eq_zero_of_not_representedBy`).
    rw [zero_small T h_real, mul_zero]
    obtain h_supp | ⟨ht', ⟨i, hi⟩, h_neg⟩ := h_vanish_or_signs
    · exact zero_large T h_real h_supp
    refine centreCoeff_eq_zero_of_not_representedBy (.inr i) (fun τ ↦ ?_) hi (by simp [ht'])
      (rankTwist_eq_mul_of_splitting D) h_unit (by rwa [← ht']) int_large
    obtain ⟨N, hN⟩ : ∃ N : ℕ, card n = 2 * N := hn
    suffices (N : ℤ) < negCount (-s) + μ τ by simpa [hN]
    linarith [negCount_neg_add s, 𝔠.weight_pos τ]

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, where `W₁` has even rank, and let `D₁` split
`W₁` as `W` plus a hyperbolic plane. Let both splittings be adapted. Let `v`, `v'` be Schwartz
vectors in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)`, `(X, V')` and let `ρ ≥ 0` be nonzero
near `1`. Suppose that the real slices of `v` vanish at the points whose Gram matrix is not
represented by the signs `t'` of `V'`, or that `t' = -1` and the signs `s` of `W₁` contain a `1`
with at most half of them equal to `-1`. Then there is `K > 0` such that for every tame character
`𝔠` of weight `μ`, if `IsPeriodIdentity` holds with weight `ρ` and period `I₀`, then there is a
number `C` with `‖C‖ = K * ‖I₀‖` such that for every integral `z` at the ramified places the theta
integral `thetaLarge` of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ' χ z` (`χ⁻¹ ∘ det`
of the rows of `z` and the variable, ordered by `σ'`, where `χ = 𝔠.semilocalChar`) is `C` times the
theta integral `thetaSmall` of `(X, V')` on `v'` and the column datum `x ↦ χ⁻¹ (det (z x))`. -/
lemma exists_thetaLarge_eq_smul_of_isPeriodIdentity [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (hn : 2 ∣ card n)
    {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0)
    (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    ∃ K : ℝ, 0 < K ∧ ∀ (𝔠 : SplitTameChar E μ) (I₀ : ℂ), IsPeriodIdentity X D V' 𝔠 v v' ρ I₀ →
      ∃ C : ℂ, ‖C‖ = K * ‖I₀‖ ∧ ∀ z : Matrix b m (LocProd 𝔠.ramifiedPlaces), IsIntMatrix O z →
        thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z) =
          C • thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z) := by
  -- The difference `𝒟` of the two sides is a linear map on data for `V'`. At one standard datum
  -- it vanishes at self-dual lattices (`exists_centreCoeff_eq_mul_of_isPeriodIdentity`);
  -- `IsEquivariantLift.apply_eq_zero_of_areMatched` then gives `𝒟 = 0` on all standard data.
  obtain ⟨K, hK, h_coeff⟩ :=
    exists_centreCoeff_eq_mul_of_isPeriodIdentity X D V' (μ := μ) (σ' := σ') hn hρ₀ hρ_ne_near_one
      hv hv'
      h_vanish_or_signs
  refine ⟨K, hK, fun 𝔠 I₀ h_period ↦ ?_⟩
  obtain ⟨C, hC, coeff_eq⟩ := h_coeff 𝔠 I₀ h_period
  have hm : 2 ∣ card m := (dvd_add hn (dvd_mul_right 2 _)).trans D.card_eq.symm.dvd
  obtain ⟨M, 𝒟, h_rep, h𝒟⟩ := exists_isEquivariantLift_eq_thetaLarge_sub_smul X (V'.sum W₁) V' 𝔠 σ'
    hm hv hv' C
  have 𝒟_std {z : Matrix b m (LocProd 𝔠.ramifiedPlaces)} (hz : IsIntMatrix O z) :
      stdColDatum 𝔠.semilocalChar z ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar z) =
        thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z) -
          C • thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z) :=
    h𝒟 (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  refine ⟨C, hC, fun z hz ↦ sub_eq_zero.1 ?_⟩
  set z₀ : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
  have hz₀ : IsIntMatrix O z₀ := (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  obtain ⟨h_mem₀, h_diff₀⟩ := 𝒟_std hz₀
  rw [← (𝒟_std hz).right]
  refine h_rep.apply_eq_zero_of_areMatched D D₁ V' (fun T c y q g hT ↦ ?_) h_mem₀
    (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  -- the coefficient of `𝒟` at `z₀` is the difference of the two sides of `coeff_eq`
  let F : G E r → ℂ := thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z₀)
  let F' : G E r → ℂ := thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z₀)
  let p : G E r := D.radicalElement c y * D.levi (q, g)
  have hF : IsAutFunction X F :=
    (𝔠.readsAt.isTargetBounded hv (stdRowDatum_mem σ' 𝔠.semilocalChar)).isAutFunction_thetaIntegral
  have hF' : IsAutFunction X F' := (𝔠.readsAt.star.isTargetBounded hv'
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar hz₀).transpose_mem_schwartzBruhat
    ).isAutFunction_thetaIntegral
  calc D.centreCoeff ((j : E) • T) (𝒟 (stdColDatum 𝔠.semilocalChar z₀)) p
      = D.centreCoeff ((j : E) • T) F p - C * D.centreCoeff ((j : E) • T) F' p := by
        simpa only [h_diff₀, mul_one] using
          D.centreCoeff_mul_right_sub_smul hF hF' C 1 ((j : E) • T) p
    _ = 0 := sub_eq_zero.2 (coeff_eq T c y q g hT)

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RealVectors
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `σ ≥ 0` be a smooth compactly supported function on families of frames in `V' ⊕ W₁`, equal
to 1 at the frame `(1, 0)` of `V'`, let `N` be a family of exponents and `v` a Schwartz vector (all
moments finite) in the Fock space `PairFock E s t'` of `(W₁, V')`. There are `κ` and a Schwartz
vector `Λ` for `(X, V')` whose slice at an adelic matrix with infinite components `x w`
(`atRealPlace`) is `σ (x, 0) * ‖∏ w, det (x w) ^ N w‖ ^ 2 * κ` times `v`, and whose slice at 0 for
`D.symm`, the splitting with the two isotropic frames exchanged, is `v`. -/
lemma exists_isSchwartzVector_realSlice_bump (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (N : InfinitePlace E → ℕ)
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_cpt : HasCompactSupport σ) (hσ₀ : ∀ x : InfinitePlace E → Matrix (b ⊕ n) b ℂ, 0 ≤ σ x)
    (hσ₁ : σ (fun _ : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) = 1)
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ (κ : ℂ) (Λ : PairFock E r t'),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
        ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
          ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ N w‖ ^ 2) • κ) • v := by
  let C := placeMatrices E b b
  let τ (x : InfinitePlace E → Matrix b b ℂ) : ℝ :=
    σ (fun w ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * x w) * ‖∏ w, (x w).det ^ N w‖ ^ 2
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    refine .mul (by fun_prop) (.norm_sq ℂ ?_)
    simp only [det_apply]
    fun_prop
  -- `x` is recovered from the frame `(x, 0)`, which lies in the support of `σ`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine (hσ_cpt.image_of_continuous (C.symm ∘ fun (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) w ↦
      (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)ᴴ * x w)).closure_of_subset fun x hx ↦
      ⟨fun w ↦ fromRows 1 0 * C x w, subset_closure (left_ne_zero_of_mul hx), ?_⟩
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨κ, Λ, hΛ, hΛ₀, hΛ_slice⟩ := exists_isSchwartzVector_realSlice_eq D V' (τ ∘ C) τ_smooth hv
    τ_cpt
    (fun _ ↦ mul_nonneg (hσ₀ _) (sq_nonneg _)) (C.symm fun _ ↦ 1) (by simp [τ, hσ₁])
  exact ⟨κ, Λ, hΛ, hΛ₀, fun x ↦ by simp [realSlice_eq_slice_placeMatrices_symm, hΛ_slice, τ, C]⟩

/-- Let `γ`, `k`, `σ` be smooth Witt data near `x₀ = fromRows 1 0` (`IsWittBump`): for frames `y`
where the bump function `σ` is nonzero, `y` lies in the span of `k y * x₀` with `k y` unitary, and
`γ` inverts the Gram matrix of `y`; `frameProjection γ x` is the projection of `x₀` to the span of
`x`, formed with `γ`. Let `D` be an adapted Witt decomposition of the Hermitian space `X` as `W₁`
plus `card b` hyperbolic planes, let `W₁` have rank `2 j` and split off a hyperbolic plane by `D₁`,
let `V'` have rank `card b`, and let `𝔠` be a tame character of weight `μ`, with automorphic
character `ν = 𝔠.character`. Let `v₁` be a Schwartz vector (all moments finite). Suppose that the
slice of `Φ` at `x` is `exchangeSection` at `x` and `y = frameProjection γ ∘ x`, namely
`(σ y * σ x' * κ * ∏ w, conj (det (x' w)₁) ^ (2 * μ w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (j - μ w)` on the unitary group of
`t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`, and that the slice of `Λ` at `x` is
`σ (x, 0) * ‖∏ w, det (x w) ^ (j + μ w)‖ ^ 2 * κ` times `v`. Then `IsPeriodIdentity` holds: for each
`h` at infinity there is `p` in `U V' × U W₁` such that for all invertible `B` the theta functional
of the slice of `Φ` at `(p h)⁻¹ (B, 0)`, moved by `p h` and integrated over the adelic quotient of
`U W₁`, is `ρ h * I₀ / (ν(z / z̄) |z| ^ j)` times the theta functional of the slice of `Λ` at `B`.
Here `z` is the idele with infinite part `det B` and finite part 1, `ρ h` is `σ` at the projections
of `x₀` to the spans of `(h w)⁻¹ * x₀`, and the period `I₀` is the value at `1` of the theta
integral `thetaLarge` over `U W₁` with real part `v₁` and, at the ramified places of `𝔠`, the
function `stdColDatum`. -/
lemma IsWittBump.isPeriodIdentity {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') {j : ℕ}
    (hj : Fintype.card n = 2 * j) {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) {κ : ℂ} {v : PairFock E s t'}
    {v₁ : PairFock E s s} (hv₁ : IsSchwartzVector v₁) {Φ : PairFock E r (t' ⊕ᵥ s)}
    {Λ : PairFock E r t'}
    (hΦ : ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ = exchangeSection σ k j μ κ v v₁
      (frameProjection (t' := t') (s := s) γ ∘ atRealPlace x) (atRealPlace x))
    (hΛ : ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
      ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
        ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ (j + μ w)‖ ^ 2) • κ) • v) :
    IsPeriodIdentity X D V' 𝔠 Φ Λ
      (fun h : GInf E (t' ⊕ᵥ s) ↦ σ (frameProjection (t' := t') (s := s) γ ∘
        fun w : InfinitePlace E ↦ (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)))
      (thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1) := by
  -- Fix `h` and let `y` be these projections. If `σ y ≠ 0`, then `h * k y` keeps the span of `x₀`,
  -- so it is block diagonal. Its blocks give a point at which the moved slice of `Φ` is a multiple
  -- of the product vector of `v` and `v₁`.
  intro h
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x₁ (w : InfinitePlace E) : Matrix (b ⊕ n) b ℂ := (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀
  have gram₁ (w : InfinitePlace E) : (x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w = signMatrix t' := by
    rw [U.gram_invariant, gram_signMatrix_fromRows_one_zero]
  have γ_inv (w : InfinitePlace E) : γ ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w) =
      ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w)⁻¹ := by
    rw [gram₁, ← gram_signMatrix_fromRows_one_zero t' s, hW.inv_gram_base]
  let y : InfinitePlace E → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) γ ∘ x₁
  obtain ⟨u, q, huq⟩ : ∃ (u : GInf E t') (q : GInf E s), σ y ≠ 0 → ∀ w : InfinitePlace E,
      (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * (u w : Matrix b b ℂ) = x₁ w ∧
        U.sum (signMatrix_sum t' s) (u w, (q w)⁻¹) * h w * k (y w) = 1 := by
    by_cases hσ : σ y = 0
    · simp [hσ]
    have hframe (w : InfinitePlace E) : ∃ c : Matrix b b ℂ,
        (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * c = x₁ w ∧
          cᴴ * signMatrix t' * c = signMatrix t' :=
      (hW.exists_mul_fromRows_mul_eq_of_ne_zero hσ w).imp fun c hc ↦
        hc.imp_right (·.trans (gram₁ w))
    obtain ⟨u, q, huq⟩ := exists_unitary_pair_of_frame h (k ∘ y) hframe
    exact ⟨u, q, fun _ ↦ huq⟩
  refine ⟨((u, 1), q⁻¹, 1), fun B β f x g y' ↦ ?_⟩
  -- The slice of `Φ` is read at `A = h⁻¹ x₀ u⁻¹ B`, which spans the same space as `x₁ = h⁻¹ x₀`.
  let C (w : InfinitePlace E) : GL b ℂ := (u⁻¹ w).val * B.map (evalInf w)
  have C_val (w : InfinitePlace E) :
      (C w).val = (↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B.val w := rfl
  let p : GInf E (t' ⊕ᵥ s) := (G.sum ((u, 1), q⁻¹, 1)).1 * h
  have re_A : atRealPlace (G.adeleMatrix (p, 1)⁻¹ * fromRows (m₂ := n) B.val 0) =
      fun w ↦ x₁ w * (C w).val := funext (atRealPlace_inv_sum_mul_fromRows u q⁻¹ h B.val)
  -- The group elements cancel, the moved frame is `(B, 0)`, and the period splits off `v₁`.
  have cancel (hσ : σ y ≠ 0) : p * (k ∘ y) = 1 := funext fun w ↦ (huq hσ w).2
  have moved_frame (hσ : σ y ≠ 0) : unitaryMovedFrame k y (fun w ↦ x₁ w * (C w).val) =
      fun w ↦ fromRows (atRealPlace B.val w) 0 :=
    funext fun w ↦ by simp [unitaryMovedFrame, C_val, ← (huq hσ w).1, Matrix.mul_assoc, x₀]
  have weight_eq : (fun w ↦ (Fintype.card n : ℤ) / 2 - μ w) = fun w ↦ (j : ℤ) - μ w := by simp [hj]
  rw [hΦ, hΛ, re_A, exchangeSection_frameProjection_mul k hW.inv_gram j μ κ v v₁ x₁ C γ_inv,
    weight_eq, realPairWeil_exchangeSection j μ κ v v₁ cancel moved_frame]
  simp only [map_smul, smul_eq_mul, integral_const_mul, thetaOnRealData_boxProd_eq_mul]
  -- The factor of `v₁` integrates to a theta integral that does not depend on `g`.
  rw [← thetaLarge_eq_apply_one_of_even_rank D₁ 𝔠 (Dvd.intro j hj.symm) hv₁ g]
  simp only [thetaIntegral, ← infiniteDet_apply, y, x₁, x₀, prod_conj_pow_eq_norm_div 𝔠 j, hj,
    real_smul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  push_cast
  ring

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RemovingPlanes
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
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

/-!
## Descent of the exchange identity along hyperbolic planes

The identity passes from `(W ⊕ H, V ⊕ H, U)` to `(W, V, U)` by taking constant terms along the new
isotropic line. On the side of `U` only the zero vector contributes
(`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`); on the side of `V ⊕ H` the constant term is a
cone integral. Throughout, `New.Exchange.realSlice A U 0` gives the zero term along `A` of real
data.
-/

section RemovingPlanes

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Fock _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock.MixedModel

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' p b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {u : b → ℤˣ} {W : Space E n s} {W' : Space E n' s'}

section OnePlane

/-- Removing a plane by the cone integral. Let `W` have even rank, let `A` and `X` be splittings
`W' = W ⊕ H` and `V' = V ⊕ H` with a hyperbolic plane `H`, both adapted, and let
`rk V - rk W / 2 = z` be a natural number. The identity for `(W', V', U)` at `x`, `y` gives the
identity for `(W, V, U)`, with the same `ℓ`, at the cone integral of `x` with exponent `z + 1` and
the zero term of `y`, its value at `0` in the mixed model of `A`. -/
theorem RowColExchangeIdentity.cone (U : Space E b u) {V' : Space E r' t'} (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} {ℓ : SplitTameChar E μ → ℝ}
    {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n)
    {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ} (h_rank : (card r - card n / 2 : ℤ) = z)
    {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (cone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by
  obtain ⟨C, hC_pos, h_plane⟩ :=
    exists_planeConstantTerm_eq_thetaLarge_cone A X σ' σ hn_even μ h_rank
  -- `cone` is the integral of `coneIntegrand` on the side `β = true`.
  unfold Exchange.cone
  refine h_rel.of_planeConstantTerm_eq U A X σ (β := true) (by positivity) (C := C ^ 2) fun 𝔠 ↦ ?_
  obtain ⟨γ, hγ : ‖γ‖ = C * lSharp 𝔠 (z + 1), h_term⟩ := h_plane 𝔠
  have h_const (w : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (hw : IsIntMatrix SemilocalField.O w)
      (g : G E s) :
      planeConstantTerm 𝔠 V' A σ' x w 1 g =
        γ * thetaLarge W V 𝔠 (Exchange.cone A X μ (z + 1) x) (stdRowDatum σ 𝔠.semilocalChar w) g :=
    h_term x h_rel.left w hw 1 g (.inl rfl)
  have hγ_pos : 0 < ‖γ‖ := (mul_pos hC_pos (lSharp_pos 𝔠 (by simp))).trans_eq hγ.symm
  refine ⟨γ, norm_pos_iff.1 hγ_pos, ?_, h_const⟩
  rw [h_rank, hγ, lValueProdInt_succ]
  ring

/-- Removing a plane by the cone integral on the other side of Poisson's formula. Let `W` have even
rank, let `A`, `X` be splittings `W' = W ⊕ H`, `V' = V ⊕ H` with a hyperbolic plane `H`, both
adapted, and let `rk V - rk W / 2 = -z - 1 < 0`. The identity for `(W', V', U)` at `x`, `y` gives
the identity for `(W, V, U)`, with the same `ℓ`, at `dualCone A X μ (z + 1) x` and the zero term
`realSlice A U 0 y` of `y`, its value at `0` in the mixed model of `A`. -/
theorem RowColExchangeIdentity.dualCone (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ}
    (h_rank : (card r - card n / 2 : ℤ) = -(z + 1)) {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (dualCone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by
  obtain ⟨C, hC_pos, h_plane⟩ :=
    exists_planeConstantTerm_eq_thetaLarge_dualCone A X σ' σ hn_even μ h_rank
  -- `dualCone` is the integral of `coneIntegrand` on the side `β = false`.
  refine h_rel.of_planeConstantTerm_eq U A X σ (β := false) (by positivity) (C := C ^ 2) fun 𝔠 ↦ ?_
  obtain ⟨γ, hγ : ‖γ‖ = C * lSharp 𝔠 (z + 1), h_term⟩ := h_plane 𝔠
  have h_const (w : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (hw : IsIntMatrix SemilocalField.O w)
      (g : G E s) :
      planeConstantTerm 𝔠 V' A σ' x w 1 g =
        γ * thetaLarge W V 𝔠 (Exchange.dualCone A X μ (z + 1) x) (stdRowDatum σ 𝔠.semilocalChar w)
          g :=
    h_term x h_rel.left w hw 1 g (.inl rfl)
  have hγ_pos : 0 < ‖γ‖ := (mul_pos hC_pos (lSharp_pos 𝔠 (by simp))).trans_eq hγ.symm
  refine ⟨γ, norm_pos_iff.1 hγ_pos, ?_, h_const⟩
  have h_ratio : ‖γ‖ ^ 2 * lValueProdInt 𝔠 (-(z + 1)) = C ^ 2 * lValueProdInt 𝔠 (-z) := by
    rw [hγ, lValueProdInt_neg]
    ring
  simpa [h_rank] using h_ratio

/-- Removing a plane. Let `W` have even rank, let `A` be a splitting `W' = W ⊕ H` with a hyperbolic
plane `H` that is adapted, let `V'` have one negative sign more than `V`, and let the bijections
`σ`, `σ'`, which order the rows of the data, say that `rk U + rk V = rk W` and
`rk U + rk V' = rk W'`. The identity for `(W', V', U)` at `x`, `y` gives the identity for
`(W, V, U)`, with the same `ℓ`, at some `x₀` and the zero term of `y`, its value at `0` in the mixed
model of `A`. -/
lemma exists_rowColExchangeIdentity_removing_plane (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = 1 + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by
  -- Replace `V'` by a space `V₁` with the same signs that splits over `V`.
  have h_card : card r' = card r + 2 * card Unit := by
    grind [A.card_eq, card_congr σ, card_congr σ', card_sum]
  obtain ⟨V₁, X, _⟩ := exists_isBaseAdapted Unit V t' h_card (by simp [h_negCount])
  -- The sign of `rk V - rk W / 2` decides on which side of Poisson's formula the cone is formed.
  obtain ⟨z, hz | hz⟩ : ∃ z : ℕ,
      (card r - card n / 2 : ℤ) = z ∨ (card r - card n / 2 : ℤ) = -(z + 1) := by
    cases (card r - card n / 2 : ℤ) <;> simp [Int.negSucc_eq]
  · exact ⟨_, (h_rel.congr_second_space U V₁).cone U A X σ hn_even hz⟩
  · exact ⟨_, (h_rel.congr_second_space U V₁).dualCone U A X σ hn_even hz⟩

end OnePlane

/-- Removing `card p ≥ 1` planes. Let `W` have even rank, let `A` split `W'` as `W` plus `card p`
hyperbolic planes and be adapted, let `V'` have `card p` more negative signs than `V`, and let the
bijections `σ`, `σ'`, which order the rows of the data, say that `rk U + rk V = rk W` and
`rk U + rk V' = rk W'`. The identity for `(W', V', U)` at `x`, `y` gives the identity for
`(W, V, U)`, with the same `ℓ`, at some `x₀` and the zero term `realSlice A U 0 y` of `y`, its value
at `0` in the mixed model of `A`. -/
lemma exists_rowColExchangeIdentity_removing_planes (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W p) [IsBaseAdapted A] [Nonempty p] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = card p + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by
  -- Strong induction on the number of planes.
  induction' hd : card p using Nat.strongRec with d ih generalizing p n n' r r'
  obtain _ | _ | d := d
  · cases card_ne_zero hd
  · -- One plane: index it by `Unit`.
    let e : Unit ≃ p := equivOfCardEq (by simp [hd])
    obtain ⟨B, _, hBA⟩ := exists_isBaseAdapted_reindex A e
    rw [realSlice_zero_congr U A hBA]
    exact exists_rowColExchangeIdentity_removing_plane U V' B V σ (by simp [h_negCount, hd]) hn_even
      h_rel
  · -- `B` removes `d + 1` planes, down to `W` plus one plane; `removePlanes` removes the last one.
    let e : Fin (d + 1) ⊕ Fin 1 ≃ p := finSumFinEquiv.trans (equivFinOfCardEq hd).symm
    obtain ⟨B, _, hBA⟩ : ∃ B : W'.Splitting (hyperbolicSum (Fin 1) W) (Fin (d + 1)),
        IsBaseAdapted B ∧ (B.comp (removePlanes (Fin 1) W)).k = A.k.submatrix id e ∧
          (B.comp (removePlanes (Fin 1) W)).i = A.i :=
      exists_isBaseAdapted_comp_removePlanes A e
    -- The partner of `W` plus one plane is `Y`, the space `V` plus one plane.
    let Y := hyperbolicSum (Fin 1) V
    let τ : b ⊕ (Fin 1 ⊕ Fin 1) ⊕ r ≃ (Fin 1 ⊕ Fin 1) ⊕ n :=
      equivOfCardEq (by simp +arith [← card_congr σ])
    have h_neg : negCount (hyperbolicSigns (Fin 1) ⊕ᵥ t) = card (Fin 1) + negCount t := by
      simp [negCount_sumElim, negCount_one_and_neg_one]
    obtain ⟨x₁, h_above⟩ : ∃ x₁ : PairFock E (hyperbolicSigns (Fin 1) ⊕ᵥ s)
      (hyperbolicSigns (Fin 1) ⊕ᵥ t),
        RowColExchangeIdentity (hyperbolicSum (Fin 1) W) Y U μ τ x₁ (realSlice B U 0 y) ℓ :=
      ih (d + 1) (by simp) V' B Y τ (by simp +arith [h_negCount, hd, h_neg])
        (by simpa using hn_even.add (dvd_refl 2)) h_rel
        (card_fin _)
    rw [realSlice_zero_congr U A hBA, realSlice_zero_comp]
    exact ih 1 (by simp) Y (removePlanes (Fin 1) W) V σ h_neg hn_even h_above (card_fin _)

end RemovingPlanes

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.TheoremForPartners
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-- Let `Y` have even rank and let `A` be an adapted splitting `Y = W ⊕ H` with `H` a hyperbolic
plane (its frames are orthonormal at the infinite and integral at the finite places). Let `Y₁` be
any space with the signs of `Y`, `𝔠` a tame character and `v` a Schwartz vector (all Fock moments
finite). Then the equal rank ratio `|I(1)| ^ 2 / L_*(rank / 2)` is the same for `Y₁` and `Y`, where
`I` is the theta integral of `v` and `𝔠.semilocalChar⁻¹(det)` for the pair `(Y₁, Y₁)`, resp.
`(Y, Y)`, and `L_* = lValueProdInt 𝔠` is a product of partial L-values of `𝔠`. -/
lemma equalRankThetaRatio_eq_of_signs_eq {W : Space E n s} {μ : InfinitePlace E → ℤ}
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {Y : Space E n' s'} (A : Y.Splitting W Unit) [IsBaseAdapted A] (Y₁ : Space E n' s')
    (h_even : 2 ∣ card n') (𝔠 : SplitTameChar E μ) {v : PairFock E s' s'}
    (hv : IsSchwartzVector v) :
    equalRankThetaRatio Y₁ 𝔠 v = equalRankThetaRatio Y 𝔠 v := by
  -- Changing the space moves the point and multiplies by a number of modulus one; the theta
  -- integral of `Y` is constant.
  obtain ⟨γ, hγ⟩ := exists_thetaLarge_thetaSmall_eq_circle_mul Y Y₁ Y Y₁ Y Y
  obtain ⟨⟨u, h_move⟩, -⟩ := hγ 𝔠
  simp [equalRankThetaRatio, h_move, thetaLarge_eq_apply_one_of_even_rank A 𝔠 h_even hv,
    Circle.norm_coe]

end EqualRankValue

/-!
## The exchange theorem for data modulo an ideal

`New.Exchange.exchange_theorem` exchanges a theta integral over `[U(V)]` for one over `[U(V')]`, for
finite data given by functions on matrices over `O_E / 𝔪`. It is deduced from
`New.Exchange.exchange_of_matches`, the same exchange for data on the completions at the primes of
`𝔪`, and the value `New.Exchange.exists_equalRankThetaRatio_eq_const`.
-/

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.ExplicitMatching
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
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

section Blocks

variable (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]

omit [NumberField E] in
lemma continuous_posBlockEmb : Continuous (posBlockEmb (E := E) j) := by
  simp only [continuous_pi_iff, continuous_U_iff_matrix, val_posBlockEmb_apply_coe]
  fun_prop

variable (E) in
/-- For `|z| = 1`, the point of `U(m)` that is, at every infinite place, the diagonal matrix with
entries `z⁻¹ ^ 2` on `p` and `z⁻¹` on `a`, for `m ≃ p ⊕ a`. -/
def frameTorus (z : Circle) : GInf E (1 : m → ℤˣ) :=
  fun _ : InfinitePlace E ↦ diagTorus 1 fun i : m ↦ z⁻¹ ^ (if (e.symm i).isLeft then 2 else 1)

omit [NumberField E] [DecidableEq a] [DecidableEq p] in
/-- At each place, `frameTorus E e z` has determinant `z⁻¹ ^ (2 * card p + card a)`. -/
lemma det_frameTorus (z : Circle) (τ : InfinitePlace E) :
    (frameTorus E e z τ : Matrix m m ℂ).det = ((z⁻¹ : Circle) : ℂ) ^ (2 * card p + card a) := by
  simp [frameTorus, diagTorus, reindex_equiv e, pow_add, pow_mul]

end Blocks

end New.Rows

end RealMatching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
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

/-- The invariant trace character `ψ^inv_Λ`: the sum over `γ` in `GL_{3m}` modulo `ϖ²` of the
additive character `traceChar Λ` at `x γ`, for `x` reduced modulo `ϖ²`. -/
def invariantTraceChar (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
  (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  ∑ γ : GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing,
    traceChar Λ (x.map (forgetTwist ϑ.toTameChar) * γ.val)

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
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- The finite part of the embedding of `V₀` in `V`, in the coordinates of the lattices. -/
noncomputable abbrev _root_.GRHReadable.New.Space.Splitting.iFin (D : V.Splitting V₀ p) :
    Matrix n n₀ (𝔸f E) :=
  D.iAdelic.map snd

/-- The translates of the vacuum under the finite Heisenberg operators of `x` and of `x + l`, with
`l` in the standard lattice `Ô ^ n`, agree up to a root of unity. -/
lemma exists_finHeisenbergOp_add_vacElem (W : Space E n s) (x : n → 𝔸f E) {l : n → 𝔸f E}
    (hl : l ∈ stdLattice E n) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      W.finHeisenbergOp x W.vacElem = ζ • W.finHeisenbergOp (x + l) W.vacElem := by
  -- `selfDualAddChar E` is a multiplicative shift of `ψf E`, so its values have finite order.
  refine ⟨selfDualAddChar E (star traceOneAdele * star l ⬝ᵥ x), isOfFinOrder_ψf _, ?_⟩
  rw [← W.finHeisenbergOp_finHeisenbergOp, finHeisenbergOp_vacElem hl]

attribute [local simp] _root_.GRHReadable.New.Seesaw.zeroTermFin
/-- Let `W` be a hermitian space over `E` with a point, `s` the signs of its form at the infinite
places, and let `g` be in `Gf E n`, the finite adelic unitary group. Thus `(1, g)` is the adelic
point with trivial infinite part and `W.ω (1, g)` is its Weil operator. Let `Λ = Ô ^ n` be the
standard lattice and let the `r a` be representatives of `g Λ` modulo `g Λ ∩ Λ`. Then this operator
sends the vacuum to a nonzero multiple of the sum of the finite Heisenberg translates of the vacuum
by the `r a`. -/
lemma exists_omega_vacElem_eq_sum (W : Space E n s) {g : Gf E n} {R : Type*} [Fintype R]
    {r : R → n → 𝔸f E}
    (hr_mem : ∀ a : R, r a ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g))
    (hr_rep : ∀ z ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
      ∃! a : R, z - r a ∈ stdLattice E n) :
    ∃ c ≠ (0 : ℂ), W.ω (1, g) W.vacElem = c • ∑ a : R, W.finHeisenbergOp (r a) W.vacElem := by
  -- Write `r a = g (x a)`. The `x a` represent `Λ` modulo `H = Λ ∩ g⁻¹ Λ`.
  let H : AddSubgroup (stdLattice E n) :=
    ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n)
  have h_preimage : ∀ a : R, ∃ x : stdLattice E n, g.val.val *ᵥ x.val = r a := fun a ↦
    let ⟨x, hx, h_eq⟩ := hr_mem a
    ⟨⟨x, hx⟩, h_eq⟩
  choose x hx using h_preimage
  have h_class (a : R) (z : stdLattice E n) :
      (x a : stdLattice E n ⧸ H) = z ↔ g.val.val *ᵥ z.val - r a ∈ stdLattice E n := by
    rw [QuotientAddGroup.eq, ← hx, ← mulVec_sub, sub_eq_neg_add]
    rfl
  have h_bij : Function.Bijective fun a : R ↦ (x a : stdLattice E n ⧸ H) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [h_class]
    exact hr_rep _ ⟨z, z.property, rfl⟩
  refine ⟨finMultiplier g / ‖finMultiplier g‖ ^ 2, by simp [finMultiplier_ne_zero], ?_⟩
  rw [omega_vacElem_sum, ← finsum_comp _ h_bij, finsum_eq_sum_of_fintype]
  simp only [W.finHeisenbergOp_mulVec_out_vacElem (x := x _) rfl, hx]

/-- For a finite point `g` of the unitary group, the image `g Ô ^ n` of the standard lattice is its
own dual: it consists of the `w` with `selfDualAddChar E (x* w) = 1` for all `x` in it. Here
`selfDualAddChar E` is the character of the finite adeles for which `Ô` is self-dual. -/
lemma mem_map_stdLattice_iff_selfDualAddChar (g : Gf E n) {w : n → 𝔸f E} :
    w ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      ∀ x ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
        selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  -- The standard lattice is its own dual, and `g` keeps the pairing.
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸f E, g • v = w := MulAction.surjective g w
  have h_dot (y : n → 𝔸f E) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    change star ((g : Matrix n n (𝔸f E)) *ᵥ y) ⬝ᵥ (g : Matrix n n (𝔸f E)) *ᵥ v = star y ⬝ᵥ v
    simp [star_mulVec, ← dotProduct_mulVec, ← U.inv_val_eq_conjTranspose]
  have h_mem : g • v ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      v ∈ stdLattice E n :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [h_mem, mem_stdLattice_iff_selfDualAddChar]
  simp [h_dot]

/-- For `g` unitary and `Λ` the standard lattice, `g Λ ∩ Λ` has finite index in `g Λ`. -/
lemma relIndex_map_stdLattice_ne_zero (g : Gf E n) :
    (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) ≠ 0 := by
  -- The index is the squared norm of the nonzero number `finMultiplier g`.
  intro h_zero
  have h_norm : ‖finMultiplier g‖ ^ 2 = (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) := by
    rw [norm_finMultiplier_sq, AddSubgroup.relIndex_comap]
    rfl
  simp [h_zero, finMultiplier_ne_zero] at h_norm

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
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

section Denominators

open _root_.NumberField

variable {E n n₀ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {q : ℕ}

omit [IsCMField E] in
/-- A vector `x` lies in `weightedTranslations q d` if and only if, for each index `i` and each
finite place `w` not dividing `q`, the absolute values `v` at `w` of `d i` and `x i` have product at
most one. -/
lemma mem_weightedTranslations {ι : Type*} {d x : ι → 𝔸f E} :
    x ∈ weightedTranslations q d ↔
      ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v (d i w) * v (x i w) ≤ 1 := by
  simp [weightedTranslations]

/-- The group `weightedTranslations q d` consists of the vectors `y` with denominators `d` away from
`q`: for every index `i` and every place `w` not dividing `q` one has `v (d i w) * v (y i w) ≤ 1`.
The adjoint of an integral matrix `M` maps this group to the one for `d'`, provided that `M i j`
vanishes at the conjugate place `star w` whenever `d i` and `d' j` have different valuations at
`w`. -/
lemma conjTranspose_mulVec_mem_weightedTranslations {M : Matrix n n₀ (𝔸f E)}
    (hM_int : IsIntMatrix (Ô E) M) {d y : n → 𝔸f E} {d' : n₀ → 𝔸f E}
    (hy : y ∈ weightedTranslations q d) (hM_zero : ∀ (i : n) (j : n₀) (w : FinPlace E),
      v (d i w) ≠ v (d' j w) → M i j (star w) = 0) :
    Mᴴ *ᵥ y ∈ weightedTranslations q d' := by
  -- `Mᴴ y` is the sum over the rows `i` of the conjugate of row `i` times `y i`.
  have h_rows : Mᴴ *ᵥ y = ∑ i, fun j ↦ star (M i j) * y i :=
    funext fun j ↦ by simp [mulVec, dotProduct]
  rw [h_rows]
  refine sum_mem fun i _ ↦ mem_weightedTranslations.2 fun j w hw ↦ ?_
  by_cases h_val : v (d i w) = v (d' j w)
  · calc v (d' j w) * v ((star (M i j) * y i) w)
        = v (M i j (star w)) * (v (d i w) * v (y i w)) := by simp [h_val, mul_left_comm]
      _ ≤ 1 :=
        mul_le_one' (mem_Ô.1 (hM_int i j) (star w)) (mem_weightedTranslations.1 hy i w hw)
  · simp [hM_zero i j w h_val]

/-- If `x` lies in `weightedTranslations q d`, then `i ↦ c * star (x (f i))` lies in
`weightedTranslations q` for `i ↦ star (d (f i))`. Here `c` is integral (`hc`) and `f` is any change
of indices. -/
lemma star_mem_weightedTranslations {ι X : Type*} {c : 𝔸f E} (hc : c ∈ Ô E) {d x : ι → 𝔸f E}
    (hx : x ∈ weightedTranslations q d) (f : X → ι) :
    (fun i : X ↦ c * star (x (f i))) ∈ weightedTranslations q fun i : X ↦ star (d (f i)) := by
  refine mem_weightedTranslations.2 fun i w hw ↦ ?_
  calc v (star (d (f i)) w) * v ((c * star (x (f i))) w)
      = v (c w) * v ((d (f i) * x (f i)) (star w)) := by simp [mul_left_comm]
    _ ≤ 1 := mul_le_one' (mem_Ô.1 hc w) (hx (f i) (star w) (by simpa using hw))

end Denominators

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

/-- The adele `A` such that, when `P` is disjoint from its conjugate, `1 + A` is `π` at `P`, `π̄⁻¹`
at the conjugate places and `1` elsewhere. -/
def neighbourScale : 𝔸f E :=
  idem P * ((π : 𝔸f E) - 1) + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ}
  {β : Ô E}
  {δ : 𝔸f E}

section Relations

omit [WeilData E] [Fintype X] [Fintype X'] [Fintype X'']

/-- The matrix that scales a unit vector `ρ` by a factor `1 + A` of norm one and fixes its
orthogonal complement is unitary. -/
lemma conjTranspose_mul_one_add_smul_vecMulVec {R n : Type*} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {ρ : n → R} {A : R} (hρ : star ρ ⬝ᵥ ρ = 1) (hA : star (1 + A) * (1 + A) = 1) :
    (1 + A • vecMulVec ρ (star ρ))ᴴ * (1 + A • vecMulVec ρ (star ρ)) = 1 := by
  -- The projection `Q = ρ ρ*` is hermitian and idempotent.
  set Q : Matrix n n R := vecMulVec ρ (star ρ) with hQ
  have h_adj : Qᴴ = Q := by rw [hQ, conjTranspose_vecMulVec, star_star]
  have h_sq : Q * Q = Q := by rw [hQ, vecMulVec_mul_vecMulVec, hρ, one_smul]
  have h_sum : star A + A + star A * A = 0 := by
    rw [star_add, star_one] at hA
    linear_combination hA
  calc (1 + A • Q)ᴴ * (1 + A • Q)
    _ = 1 + (star A + A + star A * A) • Q := by
      simp [h_adj, add_mul, mul_add, smul_smul, h_sq, add_smul, add_assoc, mul_comm]
    _ = 1 := by simp [h_sum]

lemma IsSplitSquarefree.natCast_eq_mul_star (hπ : IsSplitSquarefree P (N : E) π) :
    (N : 𝔸f E) = π * star (π : 𝔸f E) := by
  simpa using hπ.algebraMap_eq_mul_star

lemma IsSplitSquarefree.mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    (π : 𝔸f E) ∈ Ô E := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [hπ.v_apply]
  split_ifs
  exacts [(WithZero.exp_le_exp.2 (by simp)).trans_eq WithZero.exp_zero, le_rfl]

lemma IsSplitSquarefree.star_mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) ∈ Ô E :=
  star_mem_Ô hπ.mem_integralAdeles

/-- If `π` is a uniformiser on `P` and a unit elsewhere, then `π⁻¹` is integral off `P`. -/
lemma IsSplitSquarefree.one_sub_idem_mul_inv_mem (hπ : IsSplitSquarefree P (N : E) π) :
    (1 - idem P) * (↑π⁻¹ : 𝔸f E) ∈ Ô E := by
  rw [← idem_compl, idem_mul_mem_Ô]
  intro w (hw : w ∉ P)
  simp [idele_inv_apply_and_ne_zero, hπ.v_apply, hw]

lemma star_idem_mul_self (S : Set (FinPlace E)) :
    star (idem S) * star (idem S) = (star (idem S) : 𝔸f E) := by
  rw [← star_mul', idem_mul_self]

lemma star_mul_star_inv (π : (𝔸f E)ˣ) : star (π : 𝔸f E) * star (↑π⁻¹ : 𝔸f E) = 1 := by
  rw [← star_mul', π.mul_inv, star_one]

/-- Let `N = π π̄` with `π` a uniformiser on `P` and a unit elsewhere, and let `P` be disjoint from
its conjugate (`IsSplitSquarefree`). The adele `A = neighbourScale P π`, which is `π - 1` at `P`,
`π̄⁻¹ - 1` at the conjugate places and `0` elsewhere, has denominator at most `π̄`: the product
`π̄ A` is integral. -/
lemma star_mul_neighbourScale_mem (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) * neighbourScale P π ∈ Ô E := by
  have h_eq : star (π : 𝔸f E) * neighbourScale P π =
      star (π : 𝔸f E) * (idem P * (π : 𝔸f E) - idem P - star (idem P)) + star (idem P) := by
    rw [neighbourScale]
    linear_combination star (idem P) * star_mul_star_inv π
  have hj : idem P ∈ Ô E := idem_mem_Ô _
  rw [h_eq]
  exact add_mem (mul_mem hπ.star_mem_integralAdeles
    (sub_mem (sub_mem (mul_mem hj hπ.mem_integralAdeles) hj) (star_mem_Ô hj))) (star_mem_Ô hj)

/-- The adele `neighbourScale P π` vanishes at each place outside `P` and its conjugate. -/
lemma neighbourScale_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) :
    evalAt w (neighbourScale P π) = 0 := by
  simp [neighbourScale, star_idem, hw, hw_star]

end Relations

variable [DecidableEq X] [DecidableEq X'']

section Vanishing

omit [WeilData E]

/-- The vectors that vanish at the places of `P` and at their conjugates. For a split level `N`
these are the places above `N`. -/
def vanishingAbove (ι : Type) (P : Finset (FinPlace E)) : AddSubgroup (ι → 𝔸f E) :=
  ((idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • AddMonoidHom.id (ι → 𝔸f E)).ker

lemma mem_vanishingAbove {ι : Type} {x : ι → 𝔸f E} :
    x ∈ vanishingAbove ι P ↔ (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x = 0 :=
  .rfl

lemma mulVec_mem_vanishingAbove {ι ι' : Type} {x : ι → 𝔸f E} [Fintype ι] (M : Matrix ι' ι (𝔸f E))
    (hx : x ∈ vanishingAbove ι P) : M *ᵥ x ∈ vanishingAbove ι' P := by
  rw [mem_vanishingAbove, ← mulVec_smul, mem_vanishingAbove.1 hx, mulVec_zero]

/-- The part of a vector off `P` and its conjugate vanishes at these places. -/
lemma sub_idem_smul_mem_vanishingAbove {ι : Type} (x : ι → 𝔸f E) :
    x - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x ∈ vanishingAbove ι P := by
  rw [mem_vanishingAbove, smul_sub, smul_smul, idem_mul_self, sub_self]

end Vanishing

section Lattices

variable (X')
/-- The homomorphism `g ↦ g ⊗ 1`. Its values act on matrices with columns indexed by `X'` by left
multiplication with `g`. -/
def kroneckerOne (ι : Type) [Fintype ι] [DecidableEq ι] : Gf E ι →* Gf E (ι × X') :=
  (U.kroneckerHom (S := (1 : Matrix X' X' (𝔸f E))) (one_mul 1) (by simp)).comp
    (MonoidHom.inr (U (1 : Matrix X' X' (𝔸f E))) (Gf E ι))

end Lattices

omit [WeilData E] in
/-- The matrix of `g ⊗ 1` is the Kronecker product of that of `g` with the identity. -/
lemma coe_kroneckerOne {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) :
    (kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) =
      (g : Matrix ι ι (𝔸f E)) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  simp [kroneckerOne]

omit [WeilData E] in
/-- The action of `g ⊗ 1` on a matrix `x` multiplies each column of `x` by `g`. -/
lemma kroneckerOne_smul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) (x : ι × X' → 𝔸f E)
    (i : ι × X') :
    (kroneckerOne X' ι g • x) i = ((g : Matrix ι ι (𝔸f E)) *ᵥ fun l : ι ↦ x (l, i.2)) i.1 := by
  change ((kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) *ᵥ x) i = _
  simp [coe_kroneckerOne, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

omit [WeilData E] in
/-- The conjugate of `residueOverN y` (the adele `y w / N` at `w ∈ P`, `0` elsewhere) is unchanged
by multiplication with the conjugate of `idem P`, so it is supported at the places conjugate to
`P`. -/
lemma star_idem_mul_star_residueOverN [Fact N.Prime] (y : P → ZMod N) :
    star (idem P) * star (residueOverN y) = star (residueOverN y) := by
  rw [← star_mul', idem_mul_residueOverN]

end Unitary

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourVacuum
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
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

variable {E X X' X'' : Type}
  [Field E]
  [CMType E]
  [WeilData E]
  [Fintype X]
  [DecidableEq X]
  [Fintype X']
  [DecidableEq X']
  [Fintype X'']
  [DecidableEq X'']
  {N : ℕ}
  {P : Finset (FinPlace E)}
  {π : (𝔸f E)ˣ}
  {β : Ô E}
  {δ : 𝔸f E}

/-- The glued translate attached to a pair of finite adelic matrices `t = (t₁, t₂)`: translate the
vacuum of the edge `Hom(X ⊕ Unit, X')` by `t₁` and that of `Hom(X', X'' ⊕ Unit)` by `t₂`, and apply
`doubleLiftGluing` (the sum over residues modulo `N` at `P`) to the tensor of the two. -/
def gluedTranslate (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E)) :
    ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart :=
  doubleLiftGluing X X' P N X''
    (((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).heisenbergFinPart t.1
        ⟨((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).vacElem, vacElem_mem_finitePart⟩ ⊗ₜ
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).heisenbergFinPart t.2
        ⟨((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).vacElem, vacElem_mem_finitePart⟩)

/-! ### Translations above `N` and away from `N` -/

end Translations

/-! ### The two edges of the pair -/

section Edges

variable {E : Type} [Field E] [CMType E] [WeilData E] {ι ι' ι'' : Type} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}

/-- On a pure tensor `Φ ⊗ Ψ` of data on the two edges, `arrowTensor` is `arrowProduct Φ Ψ`. -/
lemma arrowTensor_tmul (Φ : (V.hom V').finitePart) (Ψ : (V'.hom V'').finitePart) :
    arrowTensor (Φ ⊗ₜ[ℂ] Ψ) = arrowProduct (Φ : 𝒮 (V.hom V')) (Ψ : 𝒮 (V'.hom V'')) :=
  rfl

/-- The translate by `z` of the vacuum of `Hom(V', V⁻ ⊕ V'')` is the square of `semichar` of the
first block of `z` times the image under `arrowTensor` of the tensor of two translates. These are
the vacuum of `Hom(V, V')` translated by `normNegOne` (the unit of norm `-1`) times the adjoint of
the first block of `z`, and the vacuum of `Hom(V', V'')` translated by the second block of `z`. -/
lemma finHeisenbergOp_vacElem_eq_smul_arrowTensor (z : (ι ⊕ ι'') × ι' → 𝔸f E) :
    (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      semichar (fun i : ι' × ι ↦ z (Sum.inl i.2, i.1)) ^ 2 • arrowTensor
        ((V.hom V').heisenbergFinPart
            (fun i : ι' × ι ↦ (normNegOne (E := E) : 𝔸f E) * star (z (Sum.inl i.2, i.1)))
            ⟨(V.hom V').vacElem, vacElem_mem_finitePart⟩ ⊗ₜ[ℂ]
          (V'.hom V'').heisenbergFinPart (fun i : ι'' × ι' ↦ z (Sum.inr i.1, i.2))
            ⟨(V'.hom V'').vacElem, vacElem_mem_finitePart⟩) := by
  rw [arrowTensor_tmul, heisenbergFinPart_apply_coe, heisenbergFinPart_apply_coe,
    ← arrowProduct_vacElem, finHeisenbergOp_arrowProduct]

end Edges

/-! ### The sum over the neighbour lattice -/

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleEvaluation
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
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
# Finite evaluation of edge pairs takes translates of the vacuum to admissible combinations

This file proves that the finite evaluation of a pair of edges takes translates of the vacuum to
admissible combinations. It first gives a test for membership in the lattice of a graded space whose
string has odd length. For a pair of edges it then builds an integral matrix `latticeLift`, whose
adjoint kills the shift and keeps denominators, and uses it to identify the image `L'` of `L ∩ I^⊥`
in `I^⊥ / I` with the neighbour lattice. Here `L` is the lattice of the vacuum and `I` is the
isotropic subspace of the splitting. It follows that the evaluation of a translate of the vacuum is
`0` or a root of unity times a translate of the zero term of the vacuum, and that this zero term is
a nonzero multiple of the sum of the translates of the vacuum by representatives of `L'`. The two
conditions `LiftsNeighbours` and `MatchesDenominators` are checked for the middle double lift and
for the last double lift.

Notions from other files:
* A `Space` is a hermitian space over `E` with a point, an adelic basis that is orthonormal at the
  finite places; the columns of its finite part `V.xFin` span the lattice of `V`. The space `V⁻` is
  `V` with the form negated, and `flipSum V V''` is `V⁻ ⊕ V''`.
* `Grading V N (X ⊕ Unit) m` presents `V` as the orthonormal vectors `X ⊕ Unit` plus a string of `m`
  basis vectors, in which vector `i` pairs only with vector `m - 1 - i`, to `1`, or to `-N` if it is
  the middle vector; `Grading.SpansLattice` says that the point of `V` spans the lattice of the
  basis `gradedLatticeBasis`, in which, for odd `m`, the last vector of `X ⊕ Unit` is glued to the
  middle vector of the string.
* `DoubleLiftData`, called a pair of edges `Y → Y' → Y''`, is the data of two consecutive lifts
  between graded spaces `V`, `V'`, `V''`. It identifies the part of grade zero of `V⁻ ⊕ V''` with
  `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` plus hyperbolic planes.
* `IsNeighbourVector π δ c x` lists the congruences that glue the last entries of a vector `x`
  indexed by `PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)` to the coefficient `c`.
* `selfOrConj β` is the allowed denominator: `β` on the first block of indices, `β̄` on the second.
* `IsScalingAtM N β δ κ` says that each factor of `κ` is `1` or `δ`, that `δ` has norm one and is
  `1` above `N`, that `β` is a unit above `N`, and that the denominators of `κ` are bounded by `β`
  and `β̄`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

noncomputable section

namespace New.Seesaw

/-! ## Membership in a glued lattice -/

section GluedLattice

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued

variable {n n₀ : Type} [Fintype n]

/-- Let the grading `Y` present the space `V` as `n₀ ⊕ Unit` plus a string of `m` vectors, and
suppose that the columns of `V.xFin`, the finite point of `V`, span the lattice of
`gradedLatticeBasis` for `a`, `π` and `u`, in which the last vector of `n₀ ⊕ Unit` is glued to the
middle of the string. Let `vec` have the component `x` in `n₀ ⊕ Unit`, the coordinate
`u * (π⁻¹ * x e + c)` at the middle vector of the string, where `e = Sum.inr ()` is the last index,
and `0` at the other vectors of the string. If `c`, `π̄ * x e` and the other entries of `x` are
integral, then `vec` lies in that lattice. -/
lemma inv_xFin_mulVec_mem_of_spansLattice {E : Type} [Field E] [CMType E]
    [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    {s : n → ℤˣ} {N : E} {m : ℕ} {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {V : Space E n s}
    {Y : Grading V N (n₀ ⊕ Unit) m} (hL : Y.SpansLattice a π u) (hm : Odd m) {x : n₀ ⊕ Unit → 𝔸f E}
    {c : 𝔸f E} (hx_int : ∀ i : n₀, x (Sum.inl i) ∈ Ô E)
    (hx_last : star (π : 𝔸f E) * x (Sum.inr ()) ∈ Ô E)
    (hc : c ∈ Ô E) {vec : n → 𝔸f E}
    (h_gradeZero : ∀ i : n₀ ⊕ Unit, vec (Y.indexEquiv (Sum.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv (Sum.inr b)) =
      if 2 * b.val + 1 = m then u * (↑π⁻¹ * x (Sum.inr ()) + c) else 0) :
    V.xFin⁻¹.val *ᵥ vec ∈ stdLattice E n := by
  obtain ⟨k, hk, h_point⟩ : ∃ k ∈ intGL n (Ô E),
      V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val := hL
  -- The coordinates of `vec` in `gradedLatticeBasis`: `x` on `n₀`, `π̄ * x e` at the glue vector,
  -- `c` at the middle vector of the string, and `0` elsewhere.
  let y : (n₀ ⊕ Unit) ⊕ Fin m → 𝔸f E :=
    (x ∘ Sum.inl ⊕ᵥ fun _ ↦ star (π : 𝔸f E) * x (Sum.inr ())) ⊕ᵥ
      fun b ↦ if 2 * b.val + 1 = m then c else 0
  have hy_int : y ∘ Y.indexEquiv.symm ∈ stdLattice E n := fun j ↦ by
    obtain ⟨(i | i) | b, rfl⟩ := Y.indexEquiv.surjective j <;>
      simp [y, hx_int, hx_last, hc, ite_mem]
  have h_cancel : star (↑π⁻¹ : 𝔸f E) * star (π : 𝔸f E) = 1 := by simp [← star_mul]
  have h_basis : vec = gradedLatticeBasis Y.indexEquiv a π u *ᵥ (y ∘ Y.indexEquiv.symm) := by
    funext j
    obtain ⟨i, rfl⟩ := Y.indexEquiv.surjective j
    simp only [gradedLatticeBasis, ite_eq_left hm, reindex_apply, submatrix_mulVec_equiv]
    rcases i with (i | i) | b
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal]
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal, ← mul_assoc, h_cancel]
    · -- Only the middle vector of the string is fixed by the reversal, and there the glue vector
      -- contributes `u (π̄ π)⁻¹ π̄ x e = u π⁻¹ x e`.
      have h_middle : b = b.rev ↔ 2 * b.val + 1 = m := by grind
      have h_glue : (u : 𝔸f E) * (↑π⁻¹ * star (↑π⁻¹ : 𝔸f E)) * (star (π : 𝔸f E) * x (Sum.inr ())) =
          u * (↑π⁻¹ * x (Sum.inr ())) := by
        linear_combination u * ↑π⁻¹ * x (Sum.inr ()) * h_cancel
      by_cases hb : 2 * b.val + 1 = m <;>
        simp [y, h_string, fromBlocks_mulVec, mulVec, dotProduct, h_middle,
          hb, mul_add, h_glue]
  -- The point of `V` is `gradedLatticeBasis * k` with `k` integral and integrally invertible.
  have h_inv : V.xFin⁻¹.val * gradedLatticeBasis Y.indexEquiv a π u = k⁻¹.val := by
    rw [Units.inv_mul_eq_iff_eq_mul, Units.eq_mul_inv_iff_mul_eq, h_point]
  rw [h_basis, mulVec_mulVec, h_inv]
  exact IsIntMatrix.mulVec (mem_intGL.1 hk).2 hy_int

end GluedLattice

section AdmissibleEvaluation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.Prod _root_.GRHReadable.New.Grading _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

section Lift

variable {ι ι' ι'' μ q : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype μ] [DecidableEq μ] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ Unit) m'}

variable (E) in
/-- The finite idele by which negating the form of a space scales its point: the finite part of
the conjugate of `flipIdele` for `η = normNegOne`, a unit of `Ô E` with `η̄ η = -1`. -/
def flipScale : (𝔸f E)ˣ :=
  Units.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).toMonoidHom
    (star (flipIdele normNegOne 1))

/-- The idele `flipScale E` is the conjugate of `η = normNegOne` times `ᾱ α⁻¹`, where `α` is the
finite idele of the Weil data. -/
lemma coe_flipScale :
    (flipScale E : 𝔸f E) = star (normNegOne (E := E) : 𝔸f E) * ↑(star α * α⁻¹ : (𝔸f E)ˣ) := by
  simp [flipScale, val_flipIdele, mul_assoc]

variable (V V'') in
/-- The inverse of the finite point of `V⁻ ⊕ V''` is block diagonal, with blocks the inverse point
of `V` divided by `flipScale E` and the inverse point of `V''`. -/
lemma inv_xFin_flipSum :
    (flipSum V V'').xFin⁻¹.val =
      fromBlocks ((flipScale E)⁻¹.val • V.xFin⁻¹.val) 0 0 V''.xFin⁻¹.val := by
  simp [flipScale, xFin, Space.sum, flipSpace, ← map_inv, ← smul_eq_mul_diagonal,
    ← Matrix.ext_iff]

variable (V V'') in
/-- A vector `y` of finite adeles indexed by `ι ⊕ ι''` lies in the lattice of `V⁻ ⊕ V''`, that is
`(flipSum V V'').xFin⁻¹ *ᵥ y ∈ stdLattice`, exactly if its first block, divided by `flipScale E`,
lies in the lattice of `V` and its second block lies in the lattice of `V''`. -/
lemma inv_xFin_flipSum_mulVec_mem_iff (y : ι ⊕ ι'' → 𝔸f E) :
    (flipSum V V'').xFin⁻¹.val *ᵥ y ∈ stdLattice E (ι ⊕ ι'') ↔
      V.xFin⁻¹.val *ᵥ ((flipScale E)⁻¹.val • y ∘ Sum.inl) ∈ stdLattice E ι ∧
        V''.xFin⁻¹.val *ᵥ (y ∘ Sum.inr) ∈ stdLattice E ι'' := by
  simp only [inv_xFin_flipSum, fromBlocks_mulVec, mem_stdLattice, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, zero_mulVec, add_zero, zero_add, smul_mulVec, mulVec_smul]

/-- The rows of the finite part of the point of `V'` at the basis vectors of `X' ⊕ Unit`. -/
def _root_.GRHReadable.New.Grading.gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Matrix (X' ⊕ Unit) ι' (𝔸f E) :=
  (inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl))ᵀ * V'.xFin.val

omit [WeilData E] in
/-- Let `Y'` present `V'` as `X' ⊕ Unit` plus a string of even length `m'`, and suppose that the
finite point of `V'` spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u`. For even length
this basis is the identity on `X' ⊕ Unit` and scales the string vectors by `u a⁻¹` or `u ā`. Then
the rows of the point at `X' ⊕ Unit` are integral. -/
lemma _root_.GRHReadable.New.Grading.isIntMatrix_gradeZeroRows {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u) (h_even : ¬Odd m') : IsIntMatrix (Ô E) Y'.gradeZeroRows := by
  obtain ⟨k, hk, h_point⟩ : ∃ k ∈ intGL ι' (Ô E),
      V'.xFin.val = gradedLatticeBasis Y'.indexEquiv a π u * k.val := hL
  intro l j
  have h_row : Y'.gradeZeroRows l j = k.val (Y'.indexEquiv (Sum.inl l)) j := by
    -- The row of the graded basis at an index of `X' ⊕ Unit` is that of the identity matrix.
    cases l <;>
      simp [gradeZeroRows, h_point, gradedLatticeBasis, mul_apply, inclMatrix, Matrix.one_apply,
        reindex_equiv Y'.indexEquiv, h_even]
  rw [h_row]
  exact (mem_intGL.1 hk).1 _ j

omit [WeilData E] in
/-- The adjoint of the rows of the point of `V'` at `X' ⊕ Unit` consists of the columns of the
inverse point at these basis vectors, since the form of `V'` is `1` on them. -/
lemma _root_.GRHReadable.New.Grading.conjTranspose_gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Y'.gradeZeroRowsᴴ = V'.xFin⁻¹.val * inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl) := by
  -- The inverse of the point is its adjoint times the Gram matrix, which is `1` on `X' ⊕ Unit`.
  simp [gradeZeroRows, inv_eq_left_inv V'.gram_xFin, ← Matrix.ext_iff, mul_apply, Y'.gram_eq,
    gradedGram, inclMatrix, Matrix.one_apply, reindex_equiv Y'.indexEquiv]

end Lift

end AdmissibleEvaluation

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.GoodDatum
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`New.Data.exists_isAdmissibleCombination_gluedVacuum`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.Prod _root_.GRHReadable.New.Space _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Weil _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Grading _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.TensorChain
open scoped _root_.NumberField

variable {P : Parameters} (D : Data P)

variable {X X'' : Type}

/-- The norm-one adele `D.latticeScale j = (a / ā) ^ ⌈(m - j) / 2⌉`, where `a = D.ideleA` and
`m = 2 ϱ + 2` is the length of the chain, gains one factor `a / ā` from `j = 2 i + 2` to `j = 2 i`
when `i ≤ ϱ`. -/
lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar D.ideleA * D.latticeScale (2 * i + 2) := by
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exp : (D.m - 2 * i + 1) / 2 = (D.m - (2 * i + 2) + 1) / 2 + 1 := by lia
  rw [latticeScale, latticeScale, h_exp, pow_succ']

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Seesaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Weil _root_.Valued

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

/-- An element `g` of the finite adelic unitary group that is integral away from `q` preserves the
group of vectors `x` with `d x` integral away from `q`. -/
lemma mulVec_mem_translations (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal})
    (hx : x ∈ translations n q d) : (g : Matrix n n (𝔸f E)) *ᵥ x ∈ translations n q d := by
  let M : Matrix n n (𝔸f E) := g
  have h_cols : M *ᵥ x = ∑ j : n, fun i : n ↦ M i j * x j :=
    funext fun i ↦ by rw [Finset.sum_apply, mulVec, dotProduct]
  rw [h_cols]
  refine sum_mem fun j _ i w hw ↦ ?_
  calc v ((d * (M i j * x j)) w)
    _ = v (M i j w) * v ((d * x j) w) := by rw [mul_left_comm, finAdele_mul_apply, map_mul]
    _ ≤ 1 := mul_le_one' ((hg w hw).isIntMatrix i j) (hx j w hw)

omit [Fintype n] [DecidableEq n] in
/-- If `d` is an integral adele and `x` lies in the standard lattice of integral vectors, then
`d x` is integral away from `q`. -/
lemma mem_translations_of_mem_stdLattice (hd : d ∈ Ô E) (hx : x ∈ stdLattice E n) :
    x ∈ translations n q d :=
  fun i w _ ↦ mem_Ô.1 (mul_mem hd (hx i)) w

variable [WeilData E]

/-- Let `g` in the finite adelic unitary group `Gf E n` be integral away from `q`, let `d` be an
integral adele, and let `d x` be integral away from `q`. Then `V.ω (1, g)`, with archimedean
component `1`, takes the translate of the vacuum by `x` to a finite combination of translates by
vectors `y` with `d y` integral away from `q`. The coefficients are integral away from `q`. If `p`
holds, which forces `q = 1`, the absolute sum of their images under any automorphism of `ℂ` is at
most `1`. -/
lemma isAdmissibleCombination_weil_of_mem_localLevel {s : n → ℤˣ} (V : Space E n s) {p : Prop}
    (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal}) (hd : d ∈ Ô E)
    (hx : x ∈ translations n q d) (hp : p → q = 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y V.vacElem) (translations n q d)
      q 1 p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  have h_mem (z : n → 𝔸f E) (hz : z ∈ stdLattice E n) :
      (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ translations n q d :=
    mulVec_mem_translations hg (add_mem hx (mem_translations_of_mem_stdLattice hd hz))
  -- The coefficients are roots of unity times `(finMultiplier g⁻¹)⁻¹`, a unit away from `q`.
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← Complex.mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  have h_int :
      ((1 : ℕ) : ℂ) * (finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q := by
    intro l _ hl ι
    rw [Nat.cast_one, one_mul, h_coeff, map_inv₀, norm_inv, Parameters.norm_finMultiplier_eq_one
      (localLevel_le_integralAbove_of_coprime hl (inv_mem hg)), inv_one]
  -- If `q = 1` then `g` is integral at all places, so its multiplier is `1`.
  have h_size (h_p : p) (σ : ℂ ≃+* ℂ) : ‖σ (finMultiplier g)‖ ≤ 1 := by
    have hg_int : g ∈ stdLevel E n :=
      mem_stdLevel_iff.2 fun w ↦ hg w (by simp [hp h_p, Ideal.one_notMem])
    simp [finMultiplier_eq_one_of_mem hg_int]
  simpa only [one_smul] using
    isAdmissibleCombination_weil_vacElem V (mul_one (finMultiplier g)) h_mem h_int h_size

end New.Seesaw

namespace New.Data

open _root_.NumberField _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`. The modulus `D.twistModulus ϑ 1`, the product of the chosen places and of the places of
`ϑ.Q`, divides `D.piM` times the product `ϑ.normQ` of the norms of the places of `ϑ.Q`. -/
lemma piM_mul_normQ_mem_ideal (ϑ : D.TameChar) :
    D.piM * (ϑ.normQ : 𝓞 D.E) ∈ (D.twistModulus ϑ 1).ideal := by
  have h_twist : (ϑ.normQ : 𝓞 D.E) ∈ ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := by
    rw [Nat.cast_prod, prod_coe_sort ϑ.Q fun w ↦ w.asIdeal]
    exact prod_mem_prod fun w _ ↦ absNorm_mem w.asIdeal
  have h_ideal : (D.twistModulus ϑ 1).ideal =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).asIdeal) ^ 1 *
        ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := rfl
  rw [h_ideal, pow_one, ← Rows.span_piM D]
  exact mul_mem_mul (mem_span_singleton_self _) h_twist

end New.Data
end GRHReadable
end


