-- Prove2me | Definitions.hex_c3.hex_7e.Def_GRHReadableT191
-- name    : GRHReadableT191
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T01:15:50.04274+00:00
-- url     : https://prove2.me/theorems/c37e32cf-8e53-522a-be57-a01e801fb93d
-- title:
--   Definitions bundle GRHReadableT191 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 20 declarations of that development: 20 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.UpperBound.Objects.CharactersAtLevel`, `New.UpperBound.Seesaw.AdmissibleEvaluation`, `New.UpperBound.Seesaw.SeesawIdentity`, `New.UpperBound.Seesaw.UnfoldingStages`.
--
--   **Imports.** It imports the bundle `GRHReadableT189` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT193`, `GRHReadableT214`, `GRHReadableT215`, `GRHReadableT216`, `GRHReadableT217` and `GRHReadableT223`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_50.hex_69.Def_GRHReadableT189

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.CharactersAtLevel
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of the lifts of the chain above the level N

This file shows that the characters of the lifts of the chain are unramified above the level `N`.
It identifies the character given by `New.rankTwist` and `New.AutChar.spaceChar` with a base
change. It also moves scalings at the primes dividing π, which lie above `N`, through chains of
lifts. A chain whose data at one lift are fixed by such a scaling annihilates the forms `ψ - z ψ`.

## Main definitions and results

* `New.Data.spaceChar_rankTwist`: `New.rankTwist` followed by `New.AutChar.spaceChar` gives the base
  change of the character of a lift.
* `New.Data.tensorChainLift_eq_zero_of_ramified`: for the chosen scaling `z_w` at a prime `w`
  dividing `π` and a tensor `t` of the data of the first `m` lifts, take `j < m` such that
  `ω(1, z_w)` on the factor of the lift from stage `j` to stage `j + 1` fixes `t`. Then the chain
  with the data `t` vanishes on the ramified source forms (`New.Data.ramifiedSourceForms`).

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

namespace New.Data

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ)

section Scalings

open _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable (w : D.piNPlaces)

/-- For each `l`, the finite adelic unitary groups of the definite spaces `X_l` and `X_{l+1}` act
by the twisted Weil action `ω` on the data (Schwartz functions in `(D.homX l).finitePart`) of the
theta lift `D.liftKernel ϑ l` from forms on `X_l` to forms on `X_{l+1}`, twisted by the tame
character `ϑ`.
Let `τ i` lie in the tensor product of the data for `l = 2 i` and `l = 2 i + 1`, so that it gives a
map from forms on `X_{2i}` to forms on `X_{2i+2}`; `doubleLiftChain` is the composite of the first
`p` of these maps. Let `w` be a prime dividing `π = D.piN`, the integer of `E` with `π π̄ = N` for
the level `N = D.N`. If for some `i < p` the operator `ω(1, z_w)` on the second tensor factor fixes
`τ i`, then the composite annihilates the ramified source forms: the forms on `X_0` of level
`D.levelX 0` whose translates by `z_v ^ k`, `0 ≤ k < N - 1`, have sum `0` for each prime `v`
dividing `π`, where `z_v = D.scalingGenerator v` is the chosen scaling at `v` (integral, `1` off
`v` and `v̄`, of order `N - 1` modulo `v`). -/
theorem doubleLiftChain_eq_zero_of_ramified
    {τ : ∀ i : ℕ, (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart} {i p : ℕ}
    (hi : i < p)
    (h_fix : map LinearMap.id ((D.liftKernel ϑ (2 * i + 1)).ω
      (1, scalarFin (D.X (2 * i + 1 + 1)) (D.scalingGenerator w))) (τ i) = τ i)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    doubleLiftChain (D.liftKernel ϑ) τ p φ.val = 0 := by
  -- Regroup the data into `2 * p` single factors; `ω(1, z_w)` on factor `2 * i + 1` fixes them.
  have h_regrouped : TensorChain.map (fun l : ℕ ↦ if l = 2 * i + 1 then
        (D.liftKernel ϑ l).ω (1, scalarFin (D.X (l + 1)) (D.scalingGenerator w)) else 1) (2 * p)
      (TensorChain.ofPairs τ p) = TensorChain.ofPairs τ p := by
    rw [TensorChain.map_ofPairs]
    congr! with l
    obtain rfl | h_ne := eq_or_ne l i
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      exact h_fix
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), TensorProduct.map_one,
        Module.End.one_apply]
  rw [doubleLiftChain, ← TensorChain.lift_ofPairs]
  exact D.tensorChainLift_eq_zero_of_ramified ϑ w (by omega) _ h_regrouped hφ

end Scalings

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleEvaluation
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Seesaw.DoubleLiftData end GRHReadable.New.Seesaw.DoubleLiftData
namespace GRHReadable.New.Seesaw.PairIndex end GRHReadable.New.Seesaw.PairIndex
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

section AdmissibleEvaluation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.Prod _root_.GRHReadable.New.Grading _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Seesaw.DoubleLiftData _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw.PairIndex

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

section Lift

variable {ι ι' ι'' μ q : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype μ] [DecidableEq μ] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ Unit) m'}

namespace DoubleLiftData

-- `D` is a pair of edges `Y → Y' → Y''` between the graded spaces `V`, `V'`, `V''`, where `q`
-- indexes the hyperbolic planes in grade zero.
variable {Y'' : Grading V'' N μ m''} (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'')
  (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (κ : PairIndex X X'' → 𝔸f E)

variable {P π u κ} {a : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}

/-- For a finite set of places `P`, an idele `π`, a unitary adele `u` and scaling factors `κ`, let
`B = latticeLift` be the matrix of `x ↦ A x R`. Here the columns of `A` are the lifts to `V⁻ ⊕ V''`
of the columns of `neighbourMatrix`, and `R` consists of the rows of the point of `V'` at
`X' ⊕ Unit`. Then `Bᴴ` kills `stackedStringMapFin`, the finite coordinates of the map
`V' → V⁻ ⊕ V''` made of the adjoint of `stringMap` for `V → V'` and of `stringMap` for `V' → V''`;
these maps only move vectors of the strings. -/
lemma conjTranspose_latticeLift_mulVec_stackedStringMapFin :
    (D.latticeLift P π u κ)ᴴ *ᵥ stackedStringMapFin Y Y' Y'' = 0 := by
  -- `Bᴴ` first restricts a map to `X' ⊕ Unit`. There the shift vanishes, as the two string maps
  -- only move vectors of the strings.
  have h_vanish : (stackedStringMap Y Y' Y'').map Prod.snd *
      inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl) = 0 := by
    simp [mul_inclMatrix, ← Matrix.ext_iff, stackedStringMap, Y.formAdjoint_apply Y', stringMap,
      stringReversal, reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]
  have h_adjoint : (D.latticeLift P π u κ)ᴴ =
      (D.neighbourLift P π u κ)ᴴ ⊗ₖ (Y'.gradeZeroRowsᴴ)ᵀ := conjTranspose_kronecker _ _
  rw [h_adjoint, stackedStringMapFin, finCoord_homAtPoint, kronecker_mulVec_eq_matrixToVec,
    vecToMatrix_matrixToVec]
  simp [Matrix.mul_assoc, conjTranspose_gradeZeroRows, h_vanish]

variable [Fact N.Prime]

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated.
For a unitary adele `u`, let `B = latticeLift` be the matrix of `x ↦ A x R`, where the columns
of `A` are the lifts to `V⁻ ⊕ V''` (`liftVector` for `u` and `κ`) of the columns of
`neighbourMatrix` and `R` consists of the rows of the point of `V'` at `X' ⊕ Unit`.
Let `g = latticeUnitary` be the unitary `(κ γ) ⊗ 1`, with `γ = neighbourMatrix` and `κ` read as a
diagonal matrix. Then `B x` is the image of `g x` in `Hom (V', V⁻ ⊕ V'')` (by `iFin`) plus a vector
of the isotropic subspace `I` of the splitting of `D`. Its coordinates in the basis
`isotropicBasisFin` of `I` are `isotropicCoeff` applied to `x`: zero in positive grade and
`planeCoeff ⊗ 1` at the hyperbolic planes, which `q` indexes. So `B x` lies in `I^⊥` and has the
class `g x` in `I^⊥ / I`. -/
lemma latticeLift_eq_latticeUnitary_add_isotropic (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    D.latticeLift P π u κ =
      D.splitting.iFin * (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val +
        D.splitting.isotropicBasisFin * isotropicCoeff q Y Y' Y'' P π u := by
  let f : E →+* 𝔸f E := algebraMap E (𝔸f E)
  let Z : Space E (PairIndex X X'') (-1 ⊕ᵥ 1) :=
    flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit))
  let S : (hyperbolicSum q Z).Splitting Z q := removePlanes q Z
  -- In the part of grade zero, a lifted column is the column of `κ γ` in
  -- `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)`, with `γ = neighbourMatrix`, plus an isotropic vector of the
  -- planes.
  let M : Matrix ((q ⊕ q) ⊕ PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
    S.i.map f * (Z.xFin.val * (diagonal κ * neighbourMatrix X X'' P π)) +
      S.k.map f * planeCoeff q P π u
  let A : Matrix (ι ⊕ ι'') ((q ⊕ q) ⊕ PairIndex X X'') (𝔸f E) :=
    (flipSum V V'').xFin⁻¹.val * D.zeroPart.incl.map f
  have h_neighbourLift_eq : D.neighbourLift P π u κ = A * M := by
    ext1 i j
    have h_column : M.col j =
        ((0 : q → 𝔸f E) ⊕ᵥ fun _ : q ↦ (flipScale E : 𝔸f E) * u * neighbourCoeff X X'' P π j) ⊕ᵥ
          ((fun _ : X ⊕ Unit ↦ (flipScale E : 𝔸f E)) ⊕ᵥ (1 : X'' ⊕ Unit → 𝔸f E)) * κ *
            (neighbourMatrix X X'' P π).col j := by
      simp [funext_iff, mul_apply, planeCoeff, M, S, Z, removePlanes, flipScale, xFin, Space.sum,
        flipSpace, ← mul_assoc, diagonal_apply, Matrix.one_apply, fromRows_map, fromBlocks_map]
    rw [neighbourLift, transpose_apply, of_apply, liftVector, ← h_column, mulVec_mulVec]
    rfl
  -- The image of `κ γ ⊗ 1` and that of `planeCoeff ⊗ 1` are Kronecker products with the same
  -- second factor, and their first factors add up to that of `latticeLift`.
  let R : Matrix ι' (X' ⊕ Unit) (𝔸f E) :=
    V'.xFin.valᵀ * inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl)
  obtain ⟨h_iFin, h_isotropic⟩ : D.splitting.iFin = (A * (S.i.map f * Z.xFin.val)) ⊗ₖ R ∧
      D.splitting.isotropicBasisFin * isotropicCoeff (X'' := X'') q Y Y' Y'' P π u =
        (A * (S.k.map f * planeCoeff q P π u)) ⊗ₖ R := by
    constructor <;>
      simp [A, R, S, Z, f, iFin, iAdelic, isotropicBasisFin, kAdelic, isotropicCoeff, Space.ratMap,
        splitting,
        Splitting.comp, homTarget, Space.hom, GradeZeroPart.splitting, homZeroPart,
        GradeZeroPart.hom, ← RingHom.coe_snd, ← RingHom.coe_comp, inclMatrix, xFin, toAdele,
        ← map_inv, ← submatrix_map, Matrix.mul_assoc, map_kronecker, fromCols_map,
        fromCols_mul_fromRows, ← mul_kronecker_mul, transpose_map]
  rw [coe_latticeUnitary hP, latticeLift, h_neighbourLift_eq, h_iFin, h_isotropic, gradeZeroRows,
    transpose_mul, transpose_transpose]
  simp [M, R, Matrix.mul_add, Matrix.mul_assoc, add_kronecker, ← mul_kronecker_mul]

/-- Let `P` contain one place of each conjugate pair above `N`, let `π` be the matching idele and
`κ` scaling factors with values `1` or `δ`. Suppose that the point of `V'` spans the lattice of
its grading `Y'` and that all neighbour vectors lift to the lattice of `V⁻ ⊕ V''`. Then the matrix
`B = latticeLift` of the pair of edges `D : Y → Y' → Y''` is integral:
its columns lie in the lattice `L` of the vacuum of `Hom (V', V⁻ ⊕ V'')`. -/
lemma isIntMatrix_latticeLift (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)} (hL : Y'.SpansLattice a π u')
    (h_lift : D.LiftsNeighbours π u κ δ) : IsIntMatrix (Ô E) (D.latticeLift P π u κ) := by
  intro i j
  have h_entry : D.neighbourLift P π u κ i.1 j.1 ∈ Ô E :=
    h_lift _ _ (isNeighbourVector_col_neighbourMatrix hP hπ hκ j.1) i.1
  rw [latticeLift, kroneckerMap_apply, transpose_apply]
  exact mul_mem h_entry
    (Y'.isIntMatrix_gradeZeroRows hL (Nat.not_odd_iff_even.2 D.even_length_middle) j.2 i.2)

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated. Suppose that the point of `V'` spans the
lattice of `gradedLatticeBasis` for `a`, `π`, `u'` (`hL`) and that every solution of the
congruences `IsNeighbourVector` lifts to the lattice of `V⁻ ⊕ V''` (`h_lift`). Let `L` be the
standard integral lattice of `Hom (V', V⁻ ⊕ V'')` and `I` the isotropic subspace of the splitting
of `D`. Then the image of `L ∩ I^⊥` in `I^⊥ / I` is `neighbourLattice`, the image of the standard
lattice under `latticeUnitary`. -/
lemma zeroTermLattice_splitting_eq (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    zeroTermLattice D.splitting = neighbourLattice (X' ⊕ Unit) hπ hκ := by
  -- The neighbour lattice lies in the image of `L ∩ I^⊥`, and both lattices are their own duals.
  have h_le : neighbourLattice (X' ⊕ Unit) hπ hκ ≤ zeroTermLattice D.splitting :=
    map_stdLattice_le_zeroTermLattice (D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ)
      (D.isIntMatrix_latticeLift hP hπ hκ hL h_lift)
  exact zeroTermLattice_eq_map_of_le D.splitting h_le

section

omit [Fintype X']

omit [Fact N.Prime] in
/-- Let `P` contain one place of each conjugate pair above `N` (`hP`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`). Write `d = selfOrConj β`, which is `β` on the first block of indices
and `β̄` on the second. Suppose that `d l` and `d b * κ b` have the same valuation `v` at every
finite place whenever the entry `(l, b)` of the inclusion of `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` in
`V⁻ ⊕ V''` is nonzero (`h_match`). If `d i` and `d j * κ j` have different valuations at `w`, then,
for every idele `π` and unitary adele `u`, the entry `(i, j)` of `neighbourLift`, the matrix of the
lifted columns of `neighbourMatrix`, vanishes at the conjugate place `star w`. -/
lemma evalAt_neighbourLift_eq_zero (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) {i : ι ⊕ ι''} {j : PairIndex X X''} {w : FinPlace E}
    (h_ne : v (selfOrConj β i w) ≠ v ((selfOrConj β j * κ j) w)) :
    evalAt (star w) (D.neighbourLift P π u κ i j) = 0 := by
  -- Above `N` all denominators are units, so `w` is not above `N`.
  have hw : ¬(w ∈ P ∨ star w ∈ P) := by
    rw [← hP.natCast_mem_iff]
    intro hN
    have h_κ : κ j w = 1 := by
      rcases hκ.eq_one_or_eq j with h_val | h_val <;> simp [h_val, hκ.apply_eq_one w hN]
    exact h_ne (by simp [v_selfOrConj_eq_one hκ _ hN, h_κ])
  obtain ⟨hw_P, hw_star⟩ := not_or.1 hw
  rw [neighbourLift, transpose_apply, of_apply, mulVec, dotProduct, map_sum]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : D.zeroPart.incl l (Sum.inr j) = 0
  · rw [map_mul, D.evalAt_liftVector_eq_zero hw_star (by rwa [star_star]) hl, mul_zero]
  · -- Here `i` and `l` lie in different blocks, and the point of `V⁻ ⊕ V''` is block diagonal.
    have h_val : v (selfOrConj β l w) = v ((selfOrConj β j * κ j) w) := h_match l j hl w
    rw [inv_xFin_flipSum]
    rcases i with i | i <;> rcases l with l | l
    · exact absurd h_val h_ne
    · simp
    · simp
    · exact absurd h_val h_ne

omit [Fact N.Prime] in
/-- Let `P` contain one place of each conjugate pair above `N` (`hP`) and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N` (`hκ`). Let `D` be double-lift data for `Y`, `Y'`, `Y''`
whose matrix `B = D.latticeLift P π u κ` is integral (`h_int`) and whose denominators match through
`κ` (`h_match`). Then `Bᴴ` keeps the allowed denominators up to `κ`: if each entry of `y` in a row
`(i, i')`, times `selfOrConj β i`, is integral at the places not dividing `n`, then so is each entry
of `Bᴴ y` in a row `(j, j')`, times `selfOrConj β j * κ j`. -/
lemma conjTranspose_latticeLift_mulVec_mem (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ))
    {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) :
    (D.latticeLift P π u κ)ᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 * κ j.1 := by
  exact conjTranspose_mulVec_mem_weightedTranslations h_int hy fun i j w h_ne ↦
    mul_eq_zero_of_left (D.evalAt_neighbourLift_eq_zero hP hκ h_match h_ne) _

end

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Let `D` be the data of two consecutive lifts between the graded hermitian
spaces `V`, `V'`, `V''`, and let `V⁻` be `V` with the form negated. For a unitary adele `u`, let
`B = latticeLift` be the matrix of `x ↦ A x R`, where the columns of `A` are the lifts to `V⁻ ⊕ V''`
(`liftVector` for `u` and `κ`) of the columns of `neighbourMatrix` and `R` consists of the rows of
the point of `V'` at `X' ⊕ Unit`. Let `g = latticeUnitary` be the unitary `(κ γ) ⊗ 1` with
`γ = neighbourMatrix`, and let `iFin` be the inclusion of
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` in `Hom (V', V⁻ ⊕ V'')` given by the splitting of `D`.
If `y` vanishes above `N`, then `g Bᴴ y` is the orthogonal projection `iFinᴴ y` of `y`. -/
lemma latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val *ᵥ (D.latticeLift P π u κ)ᴴ *ᵥ y =
      D.splitting.iFinᴴ *ᵥ y := by
  -- The isotropic part `c` of the lift is supported above `N`, where `y` vanishes.
  set e : 𝔸f E := idem (P : Set (FinPlace E)).conjClosure with he
  set c : Matrix _ (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
    isotropicCoeff q Y Y' Y'' P π u with hc
  have h_support : e • c = c := by
    ext1 (r | r) j
    · exact mul_zero e
    · -- The entry at a plane is that of `planeCoeff ⊗ 1`.
      let r₁ : 𝔸f E := (1 : Matrix (X' ⊕ Unit) (X' ⊕ Unit) (𝔸f E)) r.2 j.2
      change e * (flipScale E * u * neighbourCoeff X X'' P π j.1 * r₁) =
        flipScale E * u * neighbourCoeff X X'' P π j.1 * r₁
      linear_combination (flipScale E : 𝔸f E) * u * r₁ *
        idem_conjClosure_mul_neighbourCoeff hπ j.1
  have h_isotropic : cᴴ *ᵥ D.splitting.isotropicBasisFinᴴ *ᵥ y = 0 := by
    rw [← h_support, conjTranspose_smul, he, star_idem_conjClosure, smul_mulVec, ← mulVec_smul,
      mem_vanishingAbove.1 (mulVec_mem_vanishingAbove _ hy), mulVec_zero]
  rw [D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul,
    add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_isotropic, add_zero,
    ← U.inv_val_eq_conjTranspose]
  exact smul_inv_smul (latticeUnitary (X' ⊕ Unit) hπ hκ) _

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Suppose that, for a unitary adele `u`, the matrix `latticeLift` built from the
lifted columns of `neighbourMatrix` is integral, that the denominators match through `κ`, and that
`y` vanishes above `N`. If each entry of `y` in a row `i`, times `selfOrConj β i`, is integral at
all places not dividing `n`, then the orthogonal projection `iFinᴴ y` of `y` to
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` has the same property. -/
lemma conjTranspose_iFin_mulVec_mem (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) (h_match : D.MatchesDenominators κ β)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1)
    (hy_vanish : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    D.splitting.iFinᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 := by
  -- The projection is `g Bᴴ y = κ Bᴴ y`.
  have h_scaled : D.splitting.iFinᴴ *ᵥ y = fun j ↦ κ j.1 * ((D.latticeLift P π u κ)ᴴ *ᵥ y) j := by
    rw [← D.latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec hP hπ hκ hy_vanish (u := u)]
    exact latticeUnitary_smul_of_mem_vanishingAbove hπ hκ (mulVec_mem_vanishingAbove _ hy_vanish)
  intro j w hw
  rw [h_scaled, ← mul_assoc]
  exact D.conjTranspose_latticeLift_mulVec_mem hP hκ h_match h_int hy j w hw

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated.
Suppose that, for a unitary adele `u`, the matrix `latticeLift` built from the lifted columns of
`neighbourMatrix` is integral, and that `y` vanishes above `N`. Let `φ = vacElem` be the vacuum
(Gaussian times twisted lattice indicator) of `V'.hom (flipSum V V'') = Hom (V', V⁻ ⊕ V'')`. The
map `D.finEval` translates by `stackedStringMapFin`, takes the finite constant term `zeroTermFin`
along the splitting of `D`, and applies a left inverse of `arrowTensor`, the map that joins data on
`Hom (X ⊕ Unit, X' ⊕ Unit)` and on `Hom (X' ⊕ Unit, X'' ⊕ Unit)`. Its value on the Heisenberg
translate of `φ` by `y` is `0` or a root of unity times that left inverse applied to the constant
term of `φ` translated by the orthogonal projection `iFinᴴ y`. -/
lemma exists_finEval_finHeisenbergOp_vacElem (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      D.finEval (finHeisenbergOp (V'.hom (flipSum V V'')) y (vacElem (V'.hom (flipSum V V'')))) =
        ζ • arrowTensor.leftInverse
          ((stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y)
            (zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))))) := by
  -- The evaluation first translates by the shift `τ`, which `Bᴴ` kills. The two translations
  -- compose to the translation by `τ + y` up to the root of unity `ξ`.
  let W := V'.hom (flipSum V V'')
  let τ : (ι ⊕ ι'') × ι' → 𝔸f E := stackedStringMapFin Y Y' Y''
  let ξ : ℂ := selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ τ)
  have h_shift :
      (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val *ᵥ (D.latticeLift P π u κ)ᴴ *ᵥ (τ + y) =
        D.splitting.iFinᴴ *ᵥ y := by
    simp [τ, mulVec_add, conjTranspose_latticeLift_mulVec_stackedStringMapFin,
      D.latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec hP hπ hκ hy]
  obtain ⟨ζ, hζ, h_zeroTerm⟩ : ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      zeroTermFin D.splitting (W.finHeisenbergOp (τ + y) W.vacElem) =
        ζ • (stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y)
          (zeroTermFin D.splitting W.vacElem) := by
    rw [← h_shift]
    exact exists_zeroTermFin_finHeisenbergOp_eq_smul
      (D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ) h_int (τ + y)
  refine ⟨ξ * ζ, hζ.imp (fun h ↦ by simp [h]) (isOfFinOrder_ψf _).mul, ?_⟩
  -- By definition `finEval` translates by `τ` and then reads the zero term on the two edges.
  change arrowTensor.leftInverse
    (zeroTermFin D.splitting (W.finHeisenbergOp τ (W.finHeisenbergOp y W.vacElem))) = _
  rw [finHeisenbergOp_finHeisenbergOp, map_smul, h_zeroTerm, map_smul, map_smul, mul_smul]

open scoped _root_.Classical in
/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Let `D` be the data of two consecutive lifts between the graded hermitian
spaces `V`, `V'`, `V''`, and let `V⁻` be `V` with the form negated. Suppose that the point of `V'`
spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u'` (`hL`) and that every solution of the
congruences `IsNeighbourVector` lifts, with `u` and `κ`, to the lattice of `V⁻ ⊕ V''` (`h_lift`).
Then the finite constant term `zeroTermFin`, along the splitting of `D`, of the vacuum of
`Hom (V', V⁻ ⊕ V'')` is a nonzero multiple of the sum of the translates of the vacuum of
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` by the vectors `neighbourCosetRep r`. These represent
`neighbourLattice`, the image of the standard lattice under `latticeUnitary`, modulo its integral
points. Here `r` consists of residues at `P`, which give the vector `neighbourTranslation` (rows
`η ȳ / N` and `-ȳ / N` at the two last indices for residues `y`, `η = normNegOne`), and a class
modulo integral points of vectors of `neighbourLattice` that vanish above `N`
(`AwayLatticeQuotient`); the representative is the sum of that vector and a member of the class. -/
lemma exists_zeroTermFin_splitting_vacElem_eq_sum (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    ∃ c ≠ (0 : ℂ), zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))) =
      c • ∑ r : (X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ,
        (stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (neighbourCosetRep r)
          (stdPairSpace E X (X' ⊕ Unit) X'').vacElem := by
  have h_lattice : zeroTermLattice D.splitting = neighbourLattice (X' ⊕ Unit) hπ hκ :=
    D.zeroTermLattice_splitting_eq hP hπ hκ hL h_lift
  exact exists_zeroTermFin_vacElem_eq_sum D.splitting
    (fun r ↦ h_lattice.ge (neighbourCosetRep_mem_neighbourLattice hP hπ hκ r))
    fun z hz ↦ existsUnique_sub_neighbourCosetRep_mem hP hπ hκ (h_lattice.le hz)

end DoubleLiftData

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`, `V''`,
with hyperbolic planes indexed by `q`, and let `V⁻` be `V` with the form negated. Suppose that the
point of `V'` spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u'`, that the solutions of
the congruences `IsNeighbourVector` lift to the lattice of `V⁻ ⊕ V''`, and that the denominators
match through `κ`. The map `D.finEval` translates by `stackedStringMapFin`, takes the finite
constant term along the splitting of `D` and splits the result into a tensor. There is then a
constant `C` such that, for `n` prime to `N` and `y` with denominators `β` on `V⁻` and `β̄` on
`V''` away from `n`, it sends the vacuum translated by `y` to a finite combination of vectors
`C • gluedTranslate N P (t₁, t₂)` (the gluing of the tensor of the vacua translated by `t₁`, `t₂`)
with `β̄ t₁`, `β̄ t₂` integral away from `n`. The coefficients have a denominator away from `n`
that depends only on `β` and the index types, and absolute sum at most `1` under every automorphism
of `ℂ` (`IsAdmissibleEval`). -/
theorem isAdmissibleEval_finEval {Y'' : Grading V'' N μ m''} [Fact N.Prime]
    {P : Finset (FinPlace E)} {a π : (𝔸f E)ˣ} {u u' : unitary (𝔸f E)} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E}
    (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'') (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ)
    (h_match : D.MatchesDenominators κ β) :
    IsAdmissibleEval N P β D.finEval (selfOrConj β) := by
  -- Replace `y` by its part `y'` away from `N`. The evaluation is `0` or a root of unity times the
  -- translate by the projection of `y'` of the zero term of the vacuum, which is `c` times the sum
  -- over the representatives `neighbourCosetRep r` of `neighbourLattice` modulo integral points.
  have h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ) :=
    D.isIntMatrix_latticeLift hP hπ hκ hL h_lift
  classical
  let W := V'.hom (flipSum V V'')
  let Z := stdPairSpace E X (X' ⊕ Unit) X''
  obtain ⟨c, -, hc⟩ : ∃ c ≠ (0 : ℂ), zeroTermFin D.splitting W.vacElem =
      c • ∑ r : (X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ,
        Z.finHeisenbergOp (neighbourCosetRep r) Z.vacElem :=
    D.exists_zeroTermFin_splitting_vacElem_eq_sum hP hπ hκ hL h_lift
  refine ⟨c * Fintype.card (AwayLatticeQuotient (X' ⊕ Unit) hπ hκ), fun n p hn y hy ↦ ?_⟩
  obtain ⟨ξ, hξ, y', hy', hy'_vanish, h_away⟩ : ∃ ξ : ℂ, IsOfFinOrder ξ ∧
      ∃ y' ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        y' ∈ vanishingAbove ((ι ⊕ ι'') × ι') P ∧
          W.finHeisenbergOp y W.vacElem = ξ • W.finHeisenbergOp y' W.vacElem :=
    exists_finHeisenbergOp_vacElem_eq_of_coprime hP hκ W hn hy
  obtain ⟨ζ, hζ, h_value⟩ : ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      D.finEval (W.finHeisenbergOp y' W.vacElem) = ζ • arrowTensor.leftInverse
        (Z.finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y') (zeroTermFin D.splitting W.vacElem)) :=
    D.exists_finEval_finHeisenbergOp_vacElem hP hπ hκ h_int hy'_vanish
  -- The projection of `y'` has the same denominators as `y'`.
  have h_den : D.splitting.iFinᴴ *ᵥ y' ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 :=
    D.conjTranspose_iFin_mulVec_mem hP hπ hκ h_match h_int hy' hy'_vanish
  rw [h_away, map_smul, h_value, hc, map_smul, map_smul]
  simp only [mul_smul]
  -- Roots of unity and zero keep a combination admissible, and the constant is pulled out.
  refine IsAdmissibleCombination.smul_of_eq_zero_or_isOfFinOrder
    (IsAdmissibleCombination.smul_of_eq_zero_or_isOfFinOrder ?_ hζ) (Or.inr hξ)
  exact (isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep hπ hκ p h_den
    (mulVec_mem_vanishingAbove _ hy'_vanish)).map (c • LinearMap.id)

end Lift

section Pairs

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}

/-- Let `Y`, `Y'`, `Y''` present the hermitian spaces `V`, `V'`, `V''` as orthonormal vectors
`X ⊕ Unit`, `X' ⊕ Unit`, `X'' ⊕ Unit` plus strings of `m`, `m - 1`, `m - 2` further basis vectors,
paired in reverse order, with `m` odd and `Y.genericConst = Y'.genericConst` (`h_string`). Let
`m ≠ 1` and let `dim V + dim V''` be even. The middle vectors `z`, `z''` of the strings of `V`,
`V''` have norm `-N`, so `z + z''` is isotropic in `V⁻ ⊕ V''`. Suppose that the points (adelic bases
`xFin`) of `V` and `V''` span the lattices of `gradedLatticeBasis` for `a`, `π` and `u`, `u''`, and
that `s u = η̄ δ u''`, where `η = normNegOne` has `η̄ η = -1` and `s = flipScale E` scales the point
of `V⁻`. Let `e`, `e''` be the last indices of `X ⊕ Unit`, `X'' ⊕ Unit`, and let `(c, x)` satisfy
`IsNeighbourVector π δ c x`: `δ c = c`, the entries of `x` are integral except that `x e`, `x e''`
have denominator at most `π̄`, and `x e / π ≡ c`, `x e'' / π ≡ η̄ c` modulo integral adeles. Then
the lift of `(c, x)`, with component `s x` in `X ⊕ Unit`, `x` in `X'' ⊕ Unit` and coefficient
`s u c` at `z + z''`, lies in the lattice of `V⁻ ⊕ V''`. -/
lemma liftsNeighbours_middleDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N (X'' ⊕ Unit) m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) (hm : m ≠ 1)
    {a π : (𝔸f E)ˣ} {u u'' : unitary (𝔸f E)} {δ : 𝔸f E}
    (hL : Y.SpansLattice a π u) (hL'' : Y''.SpansLattice a π u'')
    (h_scale : (flipScale E : 𝔸f E) * u = star (normNegOne (E := E) : 𝔸f E) * δ * u'') :
    (middleDoubleLift Y Y' Y'' h_string h_card hm).LiftsNeighbours π u 1 δ := by
  intro c x hx
  have h_odd : Odd m := h_string.odd_length
  have h_odd'' : Odd m'' := by grind [h_string.length_last, h_string.length_middle]
  -- The entries of the lift `y`: those of `x`, scaled by `s = flipScale E` in `X ⊕ Unit`, and
  -- `s u c` at the middle vectors `z` and `z''`.
  set y : ι ⊕ ι'' → 𝔸f E := (middleDoubleLift Y Y' Y'' h_string h_card hm).liftVector u 1 c x with
    hy
  have h_middle {k : ℕ} (hk : Odd k) (b : Fin k) : b.val = k / 2 ↔ 2 * b.val + 1 = k := by grind
  obtain ⟨hy_source, hy_string, hy_target, hy_string''⟩ :
      (∀ i : X ⊕ Unit, y (Sum.inl (Y.indexEquiv (Sum.inl i))) = flipScale E * x (Sum.inl i)) ∧
      (∀ b : Fin m, y (Sum.inl (Y.indexEquiv (Sum.inr b))) =
        if 2 * b.val + 1 = m then (flipScale E : 𝔸f E) * u * c else 0) ∧
      (∀ i : X'' ⊕ Unit, y (Sum.inr (Y''.indexEquiv (Sum.inl i))) = x (Sum.inr i)) ∧
      ∀ b : Fin m'', y (Sum.inr (Y''.indexEquiv (Sum.inr b))) =
        if 2 * b.val + 1 = m'' then (flipScale E : 𝔸f E) * u * c else 0 := by
    simp [hy, liftVector, middleDoubleLift, inclMatrix, Matrix.one_apply, mulVec, dotProduct,
      Fin.ext_iff, h_middle h_odd, h_middle h_odd'']
  refine (inv_xFin_flipSum_mulVec_mem_iff V V'' y).2 ⟨?_, ?_⟩
  · -- In `V`, after division by `s`, the entries are those of `x`, and `u c` at `z`.
    refine inv_xFin_mulVec_mem_of_spansLattice hL h_odd (x := x ∘ Sum.inl)
      (fun i : X ↦ hx.mem_of_ne _ (by simp) (by simp))
      (hx.star_mul_mem lastSource) hx.sub_source_mem (fun i ↦ ?_) fun b ↦ ?_
    · simp [hy_source]
    · simp [hy_string, mul_assoc]
  · -- In `V''` the coefficient at `z''` is `u'' η̄ δ c = u'' η̄ c`, with `η = normNegOne`.
    have h_coeff : (flipScale E : 𝔸f E) * u * c =
        u'' * (star (normNegOne (E := E) : 𝔸f E) * c) := by
      linear_combination c * h_scale + star (normNegOne (E := E) : 𝔸f E) * u'' * hx.mul_coeff
    refine inv_xFin_mulVec_mem_of_spansLattice hL'' h_odd'' (x := x ∘ Sum.inr)
      (fun i : X'' ↦ hx.mem_of_ne _ (by simp) (by simp))
      (hx.star_mul_mem lastTarget) hx.sub_target_mem hy_target fun b ↦ ?_
    simp [hy_string'', h_coeff]

end Pairs

end AdmissibleEvaluation

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.UnfoldingStages
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding the chain of lifts: double lifts and the functions of the unfolding

A double theta integral over two definite unitary groups is a coefficient of the composite of two
lifts. Two unfolding steps give the double lift of the finite evaluation. Starting from `𝒲_φ`, each
unfolding step then gives an equivariant function on the next group `R_j`. Their supports are
bounded when the source form is ramified.

## Main definitions and results

* `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq`: take the product of two
  constant terms. Integrate it over the Bessel subgroup `New.Grading.besselGroup` of `Y'`, and over
  that of `Y` against an equivariant function `W`. The result is an integral over the unitary group
  of `X`. Its integrand is `W` times a constant times a theta integral over the unitary group of
  `X'`. The theta integral is of the datum translated by `New.Seesaw.stackedStringMap` and cut down
  along `New.Seesaw.DoubleLiftData.splitting`.
* `New.Data.unfoldStage`: the function `𝒲_{k+1}` that the first `k + 1` unfolding steps leave;
  `New.Data.exists_unfoldStage_eq_algFormCoeff` evaluates it after each double lift.
* `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero`: the support lemma, in terms of graded
  lattices.

Notions from other files:
* `New.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors; `Y.inclX` embeds the unitary group of `X`.
* `New.Seesaw.DoubleLiftData`: For gradings `Y, Y', Y''` of `V, V', V''`, it identifies the
  grade-zero part of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus hyperbolic planes.
* `New.Space.Splitting.zeroTerm`: For a splitting with frames `i`, `k`, the map that sends a datum f
  to y ↦ the mean of f(i y + k b) over adelic vectors b modulo rational ones.
* `New.Seesaw.flipSum`: For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its
  form negated and V''.
* `New.Seesaw.stackedStringMap`: The adelic map (T*, T') from V' to V⁻ ⊕ V'', where
  `T = Y.stringMap Y'` and `T' = Y'.stringMap Y''`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

/-!
## Two unfolding steps and the double lift of the finite evaluation

Notation as in `New.UpperBound.Seesaw.EdgePairEvaluation`. `D : New.Seesaw.DoubleLiftData X'' q Y Y'
Y''` describes three graded spaces `V, V', V''` with definite parts. `New.Seesaw.arrowProduct` joins
data on `Hom (V, V')` and `Hom (V', V'')`, and `New.Seesaw.tripleWeil` is the joint Weil action.
`New.stdSpace E X` is the standard definite space on `X`, and `(stdSpace E X).quotMeasure`
integrates over its unitary group modulo rational points. `New.Grading.constTermAtStringMap` is the
constant term at the map `Y.stringMap Y'` along maps of positive degree. `New.algFormCoeff 1 t φ` is
the coefficient of an algebraic form `φ` at a linear form `t`.
-/

/-! ## The functions produced by the unfolding -/

namespace New.Data

open scoped _root_.Pointwise

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.UniqueFactorizationMonoid _root_.Multiset _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.Grading _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Rows _root_.Prod _root_.GRHReadable.New.Modulus _root_.ProbabilityTheory _root_.GRHReadable.New.TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
seal Finset.univ in
/-- A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the
last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear
map that turns finite data for the spaces `Y_k` into finite data for their definite parts `X_k`, is
the map `R.finEval` of `R`. Fix archimedean points `ξ k` of U(Y_k) and `x` of U(Y_{2i+2}), and a
linear form `l` on the values of algebraic forms on U(X_{2i}). There is a linear form `l''`,
independent of `ϑ`, `t`, `φ`, `y` and `ψ`, with the following property. Suppose the function
`unfoldStageOn` on the Bessel group of the grading of `Y_{2i}` is `sourceFn l ψ`. This is the
function that is equivariant for the unipotent character and equals the coefficient
`algFormCoeff 1 l ψ` of the form `ψ` on U(X_{2i}). Then for `g` in U(X), the value of `𝒲_{2i+2}` at
`Y.inclX g * (x, y (2 i + 2))` is the coefficient at `l''` of `Θ ψ`, taken at the image `R.embX g`
of `g` in U(X_{2i+2}). Here `Θ` is the composite (`liftInPairs`) of the theta lifts
`X_{2i} → X_{2i+1} → X_{2i+2}`, with kernels `D.liftKernel ϑ` and datum `evaluatedDatum ϑ y i`. -/
lemma exists_unfoldStage_eq_algFormCoeff_of_sourceFn (ξ : ∀ k : ℕ, GInf D.E (D.signsY k))
    (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1)
    {X q : Type} {s : ℕ} [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (hR : D.doubleLiftEvalY i = R.finEval) (x : GInf D.E (D.signsY (2 * i + 2)))
    (l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ l'' : (WeylIndex (D.X (2 * i + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
        (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (ψ : AlgForm (E := D.E) (D.X (2 * i)) D.columnCount (D.lastEntry (2 * i))),
      unfoldStageOn ϑ t φ ξ y (2 * i) hi.le = (D.gradingY (2 * i) hi.le).sourceFn l ψ →
      ∀ g : New.G D.E (1 : X → ℤˣ),
        unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l'' (liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
          (evaluatedDatum ϑ y i) ψ) (R.embX g) := by
  -- The integrals over the two unipotent groups leave `z` times a double theta integral over
  -- U(X_{2i}) × U(X_{2i+1}) (`h_mean`). Its datum is a real vector `v` times the evaluated finite
  -- datum (`hv`), and such an integral against the coefficient `l` is a coefficient `l''` of the
  -- double lift (`hl''`).
  choose z h_mean using R.exists_integral_constTermAtStringMap_mul_eq
  choose v hv using exists_zeroTerm_eq_integrated ξ i hi R hR x
  have lift (j : ℕ) : IsThetaLift D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (fun ϑ : D.TameChar ↦ rankTwist (D.chainChar ϑ (j + 1)))
      fun ϑ : D.TameChar ↦ (D.liftKernel ϑ j).lift :=
    isThetaLift_thetaKernel (by simp)
  choose l'' hl'' using
    integral_theta_tripleWeil_eq_lift_comp (lift (2 * i)) (lift (2 * i + 1)) (z • v) l
  refine ⟨l'', fun ϑ t φ y ψ hψ g ↦ ?_⟩
  refine .trans ?_ (hl'' ϑ (evaluatedDatum ϑ y i) ψ (R.embX g))
  -- Write the two steps as an iterated integral of a product of two constant terms and apply
  -- `h_mean`.
  simp only [unfoldStage, unfoldStageOn_succ, unfoldStep, constTermAtStringMap_movedDatum,
    ← integral_mul_const]
  refine (h_mean _ _ _ _ _ _ (isEquivariant_unfoldStageOn ϑ t φ ξ y (2 * i) hi.le)).trans ?_
  simp [hψ, hv, sourceFn_inclX, integral_const_mul]

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
seal Finset.univ in
/-- At an even stage `2 i` there is a linear form `l`, independent of the tame character `ϑ`, the
source form `φ` and the finite points `y`, such that the function `unfoldStageOn` that `2 i`
unfolding steps leave on the Bessel group `R_{2i}` is `sourceFn l (Θ φ)`: it is equivariant for the
unipotent character and equals the coefficient of `Θ φ` at `l` on U(X_{2i}). Here `Θ` is the
composite `doubleLiftChain` of the first `i` pairs of theta lifts between the definite spaces `X_k`,
with kernels `D.liftKernel ϑ` and finite data `evaluatedDatum ϑ y`. -/
lemma exists_unfoldStageOn_even_eq_sourceFn (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i ≤ 2 * D.ϱ + 1) :
    ∃ l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
        unfoldStageOn ϑ t φ ξ y (2 * i) hi =
          (D.gradingY (2 * i) hi).sourceFn l
            (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) := by
  induction i with
  | zero => exact ⟨t, fun _ _ _ ↦ rfl⟩
  | succ i ih =>
    choose l hl using ih (by omega)
    choose l'' hl'' using exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ i
      (show 2 * i < 2 * D.ϱ + 1 by omega) _ (dite_eq_left (by omega)) (ξ (2 * i + 2)) l
    -- The function is equivariant for the unipotent character (`IsEquivariant`), so it is
    -- determined by its values on the image of U(X_{2i+2}) under `inclX`.
    exact ⟨l'', fun ϑ φ y ↦ (isEquivariant_unfoldStageOn ϑ t φ ξ y _ hi).eq_sourceFn
      ⟨D.ϱ - (i + 1), by omega⟩ (hl'' ϑ t φ y _ (hl ϑ φ y))⟩

/-- Let `ϑ` be a tame character and `y k` finite points of U(Y_k). The tensor
`evaluatedDatum ϑ y i` is the finite datum of the two theta lifts `X_{2i} → X_{2i+1} → X_{2i+2}`.
Let `u` be a finite point of U(X_{2i+2}) whose image in U(Y_{2i+2}), conjugated by `y (2 * i + 2)`,
lies in `levelY ϑ`: it is integral and reduces to `1` at the chosen places and at those of `ϑ.Q`.
Then `(1, u)`, acting on the second tensor factor through the Weil action `ω` of the theta kernel
`D.liftKernel ϑ (2 * i + 1)`, fixes `evaluatedDatum ϑ y i`. -/
lemma map_evaluatedDatum_of_conj_mem (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)) (i : ℕ)
    (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) {u : Gf D.E (D.X (2 * i + 1 + 1))}
    (hu : (y (2 * i + 1 + 1))⁻¹ * ((D.gradingY (2 * i + 1 + 1) hi).inclXFin u * y (2 * i + 1 + 1)) ∈
      levelY ϑ (2 * i + 1 + 1)) :
    TensorProduct.map .id ((D.liftKernel ϑ (2 * i + 1)).ω (1, u)) (evaluatedDatum ϑ y i) =
      evaluatedDatum ϑ y i := by
  -- The evaluation carries `ω(1, z)` on the data for the `Y_k` to `ω(1, u)`, where `z` is the image
  -- of `u`; the former fixes the translated datum, as the level fixes `pointDatumY`.
  let Φ (j : ℕ) : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart := translatedPointDatumY ϑ y j
  let z : Gf D.E (D.Y (2 * i + 1 + 1)) := (D.gradingY _ hi).inclXFin u
  have fix_lower :
      liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1)) = Φ (2 * i + 1) :=
    liftWeilFin_translatedPointDatumY ϑ y (2 * i + 1) hu
  have equivariant :
      D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1
          (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1))).1) =
        TensorProduct.map .id (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, u))
          (D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1 (Φ (2 * i + 1)).1)) :=
    doubleLiftEvalY_inclXFin i hi (D.chainChar ϑ (2 * i + 1 + 1)) u (Φ (2 * i)) (Φ (2 * i + 1))
  rw [fix_lower] at equivariant
  exact equivariant.symm

end Stages

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from a ramified source form
`φ`, the linear form `t` and the points `(ξ k, y k)` of U(Y_k). Let `w` be a place dividing
`π_N = D.piN`. View the chosen scaling `z_w = D.scalingGenerator w`, a finite adele of norm one, as
the point `inclXFin (scalarFin z_w)` of `U(Y_{2j+2})` that is the scalar `z_w` on the definite part
`X_{2j+2}` and the identity on the string. Suppose `x⁻¹ z_w x` lies in `levelY`: it is integral and
reduces to `1` at the chosen places and at those of `ϑ.Q`. Then `𝒲_{2j+2}` vanishes at `γ (a, x)`
for every `γ` in the Bessel group `R_{2j+2}` and every archimedean point `a`. -/
lemma unfoldStage_eq_zero_of_scalingGenerator (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : x⁻¹ * ((D.gradingY (2 * j + 1 + 1) hj).inclXFin
      (scalarFin (D.X (2 * j + 1 + 1)) (D.scalingGenerator w)) * x) ∈ levelY ϑ (2 * j + 1 + 1)) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  -- Take `(a, x)` as the outer variable: the function is a coefficient of a chain of lifts of `φ`.
  let y' : ∀ k : ℕ, Gf D.E (D.Y k) := update y (2 * j + 1 + 1) x
  let ξ' : ∀ k : ℕ, GInf D.E (D.signsY k) := update ξ (2 * j + 1 + 1) a
  choose l hl using exists_unfoldStageOn_even_eq_sourceFn t ξ' (j + 1) hj
  have h_succ : unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj γ =
      unfoldStage ϑ t φ ξ' y' (2 * j + 1) (by omega) (D.gradingY _ hj) (γ.1 * (a, x)) := by
    simp only [unfoldStageOn_succ, ξ', y', update_self]
  have value : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY _ hj) (γ.1 * (a, x)) =
      (D.gradingY _ hj).sourceFn l
        (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y') (j + 1) φ.1) γ := by
    rw [← unfoldStage_update ϑ t φ ξ y a x _ _ (Nat.lt_add_one _), ← h_succ]
    exact congrFun (hl ϑ φ y') γ
  -- `ω(1, z_w)`, acting on the last lift alone, fixes the data, so the chain annihilates `φ`.
  have h_fix := map_evaluatedDatum_of_conj_mem ϑ y' j hj (by simpa only [y', update_self] using hx)
  rw [value, D.doubleLiftChain_eq_zero_of_ramified ϑ w j.lt_succ_self h_fix hφ]
  simp [sourceFn, algFormCoeff_apply]

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from the character `ϑ`, a
ramified source form `φ`, the linear form `t` and the archimedean and finite points `(ξ k, y k)` of
U(Y_k). Let `w` be a place dividing `π_N = D.piN`, and let `x` be a finite point whose lattice `Λ'`
splits along `X_{2j+2}` at `w`: there the projection of `Λ'` to the span of the string lies in `Λ'`.
Then `𝒲_{2j+2}` vanishes at `γ (a, x)` for every `γ` in the Bessel group `R_{2j+2}` and every
archimedean point `a`. -/
lemma unfoldStage_eq_zero_of_latticeSplitsAt (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : (D.gradingY (2 * j + 1 + 1) hj).LatticeSplitsAt w x) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  obtain ⟨hz_int, hz_off⟩ := D.isScalingAt_scalingGenerator w
  have hw_ne : star w.1 ≠ w.1 := fun h ↦
    D.isSplitSquarefree_piNIdele.star_notMem w w.2 (by simp [h])
  -- The level is maximal above `w`.
  have w_notMem : w.1 ∉ (Set.range (D.levelPlaces ϑ).placeAt).conjClosure := by
    suffices (¬D.IsChosen w.1 ∧ w.1 ∉ ϑ.Q) ∧ ¬D.IsChosen (star w.1) ∧ star w.1 ∉ ϑ.Q by
      simpa [levelPlaces, range_chosenPlace]
    obtain ⟨h_chosen, h_chosen_star⟩ :=
      D.not_isChosen_of_N_mem (D.isSplitLevel_piNPlaces.natCast_level_mem w.1 w.2)
    exact ⟨⟨h_chosen, notMem_Q_of_mem_piNPlaces ϑ (.inl w.2)⟩, h_chosen_star,
      notMem_Q_of_mem_piNPlaces ϑ (.inr (by simp))⟩
  exact unfoldStage_eq_zero_of_scalingGenerator ϑ t φ ξ y hφ j hj w γ a
    (maxCompactAt_le_levelOf w_notMem (hx.conj_scalarFin_mem hw_ne hz_int hz_off))

/-- **Support**. Let `j = k + 1 ≤ 2 ϱ + 1`, so that `D.gradingY j` presents the hermitian space
`Y_j` as a definite part `X_j` of grade zero plus a string of `2 ϱ + 1 - j` graded basis vectors.
Let `𝒲_j` be the function `unfoldStage` on U(Y_j) that `j` unfolding steps leave. It is built from a
tame character `ϑ` of modulus `ϑ.Q`, a source form `φ` on U(X_0) with a linear form `t` on its
values, and adelic points `(ξ i, y i)` of U(Y_i). Assume that `φ` is ramified and that `y 0` is
integral and reduces to `1` at the chosen places (`D.chosenLevel`). Suppose `𝒲_j (a, x) ≠ 0` for an
archimedean point `a` and a finite point `x`, and let `r'` be a finite point of the Bessel subgroup
of the grading such that the lattice `Λ'` of `r' x` is graded: it contains the part in each grade of
each of its vectors. Then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. Here the idele `q = twistIdele ϑ`
generates the product of the places of `ϑ.Q`, `q̄` is its complex conjugate, `Λ` is the lattice of
`1` in `Y_j`, and `Λ⁻`, `Λ'⁻` (`latticeMinus`) are the intersections with the span of the string. -/
lemma hasLatticeBounds_of_unfoldStage_ne_zero (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms)
    (hy₀ : y 0 ∈ D.chosenLevel) (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    (a : GInf D.E (D.signsY (k + 1))) (x : Gf D.E (D.Y (k + 1)))
    (h_ne : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) hk) (a, x) ≠ 0)
    {r' : Gf D.E (D.Y (k + 1))} (hr' : r' ∈ (D.gradingY (k + 1) hk).besselFin)
    (h_graded' : (D.gradingY (k + 1) hk).IsGraded ((D.spaceY (k + 1)).lattice (r' * x))) :
    (D.gradingY (k + 1) hk).HasLatticeBounds (twistIdele ϑ).val (k + 1) (r' * x) := by
  induction k using Nat.strongRec with | ind k ih =>
  -- At some point `γ g_k` the function of the previous stage and the partial theta sum are both
  -- non-zero. The orbit of this point has a graded lattice with the bounds for `k`.
  obtain ⟨γ, hγ⟩ : ∃ γ : (D.gradingY k).besselGroup,
      unfoldStageOn ϑ t φ ξ y k (by omega) γ *
        (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
          (rankTwist (D.chainChar ϑ (k + 1))) (movedDatum ϑ ξ y k) γ.1 (a, x) ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero h_ne
  obtain ⟨r, hr, h_graded, h_bounds⟩ :
      (D.gradingY k).HasBoundedOrbit (twistIdele ϑ).val k (γ.1 * (ξ k, y k)).2 := by
    cases k with
    | zero =>
      exact (D.spansLattice_gradingY 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2)
        (by simpa using levelOf_le_stdLevel hy₀)
    | succ k =>
      -- `unfoldStageOn` at stage `k + 1` is a value of `𝒲_{k+1}`, so the induction hypothesis
      -- applies to every graded lattice in the orbit.
      let g : New.G D.E (D.signsY (k + 1)) := γ.1 * (ξ (k + 1), y (k + 1))
      have h_prev : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) (by omega)) g ≠ 0 :=
        left_ne_zero_of_mul hγ
      exact .of_forall fun r ↦ ih k .refl _ g.1 g.2 h_prev
  have term_ne : (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
      (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k) (γ.1 * (ξ k, y k)) (a, x) ≠ 0 := by
    simpa only [constTermAtStringMap, twistedPairWeil_movedDatum] using right_ne_zero_of_mul hγ
  -- Frequency: a non-zero term forces the shifted projection `Λ⁺`, scaled by
  -- `star (twistIdele ϑ) / D.ideleA`, of the lattice at stage `k` into `latticeMinus` at stage
  -- `k + 1`.
  have h_freq : (star (twistIdele ϑ) / D.ideleA).val •
      ((D.gradingY k).latticePlus (r * (γ.1 * (ξ k, y k)).2)).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) ≤
      (D.gradingY (k + 1) hk).latticeMinus (r' * x) := by
    rw [ideleA, twistIdele, star_div, div_div_div_cancel_right]
    exact smul_map_stringMapFin_latticePlus_le term_ne (D.twistModulus ϑ 1).generator
      (fun _ ↦ finHeisenbergOp_generator_smul_pointDatumY ϑ k) hr h_graded hr' h_graded'
  -- Sandwich: with the upper bound at stage `k` this gives the lower bound at stage `k + 1`.
  have h_lower : star (twistIdele ϑ).val ^ (k + 1) • (D.gradingY (k + 1) hk).latticeMinus 1 ≤
      (D.gradingY (k + 1) hk).latticeMinus (r' * x) :=
    smul_latticeMinus_le_of_map_latticePlus (map_stringMapFin_latticePlus_gradingY k hk)
      h_bounds.upper
      h_freq
  have hq_unit (w : FinPlace D.E) (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) :
      Valued.v ((twistIdele ϑ).val w) = 1 := by
    rw [valued_twistIdele, ite_eq_right (notMem_Q_of_mem_piNPlaces ϑ hw)]
  obtain h_bounds' | ⟨h_odd, w, hw, h_split⟩ :=
    (D.spansLattice_gradingY (k + 1) hk).hasLatticeBounds_or_latticeSplitsAt
      D.isSplitSquarefree_piNIdele
      hq_unit h_lower
  · exact h_bounds'
  -- Otherwise the lattice splits at a place above `π_N`, where ramification makes `𝒲_j` vanish.
  obtain ⟨j, rfl⟩ : Odd k := ⟨k / 2, h_odd.elim (by omega)⟩
  let r₀ : (D.gradingY (2 * j + 1 + 1) hk).besselGroup := ⟨(1, r'), hr'⟩
  have h_zero : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hk)
      (a, x) = 0 := by
    simpa [r₀] using unfoldStage_eq_zero_of_latticeSplitsAt ϑ t φ ξ y hφ j hk ⟨w, hw⟩ r₀⁻¹ a h_split
  exact absurd h_zero h_ne

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.SeesawIdentity
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The seesaw identity and the top of the chain

On the definite space `Y_m`, the integral of a matrix coefficient of a form on `X_m` against a form
on `Y_m` is a multiple of the inner product with the restricted form. To prove the seesaw identity,
we pair `Θ_ξ 𝒫 φ` with a form on `Y_m` and move the Bessel period up the lower chain, one lift at a
time. Each outer integral is a real integral times a weighted sum over the classes `Ω_j`. What
remains is the upper chain for the tensor `φ_ξ`, a multiple of which is the glued tensor of a chain
datum.

Notions from other files:
* `D.spaceY j`, `D.FormY j`: the space `Y_j` of the lower chain and the forms on its unitary group.
* `liftY ϑ j`, `lowerChainUpTo ϑ j`: the theta lift from `Y_j` to `Y_(j+1)` with twist `ϑ`,
  normalised by the index of its level, and the composite of the first `j` lifts.
* `D.poincareAt g t`: the Poincaré map `𝒫` from forms on `X_0` to forms on `Y_0`.
* `Grading`, `unfoldStage`: a grading of a space, with its Bessel group `R`, and the function `𝒲`
  that is left after some steps of unfolding.
* `cutPoints ϑ j`, `cutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
  them.

In the notation of the comments the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist
`ϑ`: `Θ_ξ = lowerChainUpTo ϑ`, `J_ξ(Y_j) = levelY ϑ j`. A `ξ` by itself is the tuple of real parts
of the outer variables. The lattice stabiliser `stdLevel` is written `J°`, and the index
`stdLevelIndex J` is `[J° : J]`. A tame character `ϑ` is an automorphic character of `U(1)` of
weight `0` with a finite set `ϑ.Q` of places (its modulus) outside which its tame part is trivial;
it is a twist if the tame part is nontrivial at every place of `ϑ.Q`. The chosen places, those
dividing `D.piM`, are fixed by the data `D` and do not depend on `ϑ`.

## Relation to the literature

For ramified source forms φ and every twist, the restricted definite chain of lifts of φ, with data
of controlled support and denominators, is a non-zero constant, free of φ and the twist, times the
indefinite chain of lifts of the Poincaré series of φ. The transfer of a Bessel or Fourier–Jacobi
period under one theta lift is known, locally and globally. Related work: B. Wang, Global theta
lifting and periods associated to nilpotent orbits, 2025; Gomez–Zhu, Local theta lifting of
generalized Whittaker models, 2014; Gan–Ichino, The Gross–Prasad conjecture and local theta
correspondence, 2016.

Each period in the seesaw unfolding is a constant times a finite sum over cosets of a small level,
weighted by reciprocals of stabiliser indices that divide powers of the norm of the twist's
conductor. So the coefficients of the definite chain get no new denominators away from the
conductor. Related work: Gross, Algebraic modular forms, 1999; Hsieh–Namikawa, Bessel periods and
non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang, Non-vanishing mod p of theta lifts
for (O(2n+1), Mp(4n)), 2022.
-/

noncomputable section

/-! ## Restriction to the definite space `Y_m` at the top of the chain -/

section SeesawTheorem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.MulAction
namespace New.Data
open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

/-! ### Iterated unfolding -/

/-- The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of
forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}`
with a string of `s = 2 ϱ + 1 - (k + 1)` vectors, and `a` a function of tuples `ξ` of archimedean
points of the groups `U(Y_i)`. There is a number `c` as follows, for every tame character `ϑ`,
ramified source form `φ` on `X_0`, conjugate form `z` on `Y_{k+1}` and function `S` of the classes
modulo `levelY ϑ i` of tuples `y` of finite points. Suppose that `unfoldedPeriod` at step `k`, the
integral of `z` times the function on `U(Y_{k+1})` left by `k + 1` steps of unfolding of `φ` at
`(ξ, y)`, is `a ξ` times `S` at the classes of `y` whenever `y 0 ∈ D.chosenLevel` and `y m = 1`,
where `m = 2 ϱ + 2`. Then the pairing of `z` with the image of the Poincaré series
`D.poincareAt g t φ` under the first `k + 1` lifts is `c` times `cutSum`: the sum of `S` over
`Ω_0 × ⋯ × Ω_k`, where `Ω_j = cutPoints ϑ j`, each term divided by the multiplicities
`cutMultiplicity` of its classes. -/
lemma exists_integral_mul_lowerChainUpTo_eq_cutSum
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X]
    [DecidableEq X] {s : ℕ} (Y : Grading (D.spaceY (k + 1)) D.N X s)
    (hs : s = 2 * D.ϱ + 1 - (k + 1)) (a : (∀ i : ℕ, GInf D.E (D.signsY i)) → ℂ) :
    ∃ c : ℂ, ∀ (ϑ : D.TameChar) (φ : D.ramifiedSourceForms) (z : D.ConjFormY (k + 1))
      (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → ℂ)
      (_h_period : ∀ (ξ : ∀ i : ℕ, GInf D.E (D.signsY i)) (y : ∀ i : ℕ, Gf D.E (D.Y i)),
        y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 →
          unfoldedPeriod ϑ t φ ξ y k hk Y z = a ξ * S fun i : ℕ ↦ y i),
      ∫ h : New.G D.E (D.signsY (k + 1)),
        z h * lowerChainUpTo ϑ (k + 1) (D.poincareAt g t φ) h ∂(D.spaceY (k + 1)).quotMeasure =
        c * cutSum ϑ (k + 1) (Nat.succ_le_succ hk) S := by
  -- Induction on `k`, for all `a` and `S`: the step passes from `S` to its sum over `Ω_{k+1}`.
  subst hs
  have mk_update {ϑ : D.TameChar} (y : ∀ i, Gf D.E (D.Y i)) (j : ℕ) (x : Gf D.E (D.Y j)) :
      (fun i ↦ (update y j x i : Gf D.E (D.Y i) ⧸ levelY ϑ i)) = update (fun i ↦ ↑(y i)) j ↑x :=
    funext (apply_update (fun i ↦ QuotientGroup.mk (s := levelY ϑ i)) y j x)
  induction k generalizing X a with
  | zero =>
    refine ⟨stdLevelIndex (D.chosenLevel (n := D.Y 0)) * a (update 1 0 g),
      fun ϑ φ z S h_period ↦ ?_⟩
    -- On `Ω_0` the multiplicities are `1`, and `h_period` evaluates each period `Ξ_1`.
    have h_term (c : Gf D.E (D.Y 0) ⧸ levelY ϑ 0) (hc : c ∈ cutPoints ϑ 0 hk) :
        unfoldedPeriod ϑ t φ (update 1 0 g) (update 1 0 c.out) 0 hk Y z =
          a (update 1 0 g) * (cutMultiplicity ϑ 0 hk c : ℂ)⁻¹ •
            S (update (fun i : ℕ ↦ ↑(1 : Gf D.E (D.Y i))) 0 c) := by
      rw [h_period _ _ ((mk_mem_cutPoints_zero ϑ).1 (by rwa [update_self, QuotientGroup.out_eq']))
        rfl, mk_update, QuotientGroup.out_eq']
      simp [cutMultiplicity]
    refine (integral_mul_liftY_poincareAt ϑ t φ g Y z).trans ?_
    rw [mul_assoc, cutSum, cutSum, cutSumAt, mul_sum _ _ (a _)]
    exact congrArg _ (sum_congr rfl h_term)
  | succ k ih =>
    let Y₀ : Grading (D.spaceY (k + 1)) D.N (D.X (k + 1)) (2 * D.ϱ + 1 - (k + 1)) :=
      D.gradingY (k + 1) hk
    -- `a' ξ` is what the real part of the outer variable of index `k + 1` contributes.
    choose a' integral_eq using fun ξ : ∀ i : ℕ, GInf D.E (D.signsY i) ↦
      Y₀.exists_integral_eq_sum_over_cut (stdLevel D.E (D.Y (k + 1))) fun x ↦ a (update ξ (k + 1) x)
    obtain ⟨c, hc⟩ := ih (by omega) a' Y₀
    refine ⟨c, fun ϑ φ z S h_period ↦ ?_⟩
    let z' : D.ConjFormY (k + 1) := transposedLiftY ϑ (k + 1) z
    have hz' : (D.spaceY (k + 1)).IsAutomorphic z' := z'.2.toIsAutomorphic
    -- Descend `z`. It remains to show that the period of `z'` at step `k` is `a' ξ` times the
    -- weighted sum of `S` over `cutPoints ϑ (k + 1) _`.
    refine (integral_mul_liftY ϑ (lt_m_of_le hk) z _).trans
      (hc ϑ φ z' _ fun ξ y hy_zero hy_top ↦ ?_)
    let f : New.G D.E (D.signsY (k + 1)) → ℂ := unfoldStage ϑ t φ ξ y k (by omega) Y₀ * z'.1
    have h_cut : IsStageCut ϑ (k + 1) hk (cutPoints ϑ (k + 1) hk) := isStageCut_cutPoints ϑ k hk
    have h_fix : Y₀.ratBessel.FixesLeft f := fun γ hγ x ↦ by
      simp only [f, Pi.mul_apply, fixesLeft_ratBessel_unfoldStage ϑ t φ ξ y k _ Y₀ γ hγ,
        hz'.rat_mul γ hγ.1]
    have h_cover_ne_zero (x : New.G D.E (D.signsY (k + 1))) (hx : f x ≠ 0) :
        coverMultiplicity Y₀.besselFin (stdLevel D.E (D.Y (k + 1))) (cutPoints ϑ (k + 1) hk) x.2 ≠
          0 :=
      h_cut.ne_zero_of_hasBoundedOrbit x.2 <| .of_forall fun r ↦
        hasLatticeBounds_of_unfoldStage_ne_zero ϑ t φ ξ y φ.property hy_zero k hk x.1 x.2
          (left_ne_zero_of_mul hx)
    -- The recursion, with `x` as the outer variable of index `k + 1`.
    have h_step (x : New.G D.E (D.signsY (k + 1))) :
        ∫ r : Y₀.besselGroup, f (r * x) ∂Y₀.besselMeasure =
          stdLevelIndex (levelY ϑ (k + 1)) *
            (a (update ξ (k + 1) x.1) * S (update (fun i : ℕ ↦ ↑(y i)) (k + 1) ↑x.2)) := by
      have h_next := h_period (update ξ (k + 1) x.1) (update y (k + 1) x.2)
        (by rwa [update_of_ne (by omega)]) (by rwa [update_of_ne (by omega)])
      rw [← mk_update, ← h_next, ← integral_unfoldStageOn_mul_transposedLiftY]
      congr with r
      rw [unfoldStageOn_succ, unfoldStage_update (hkl := k.lt_succ_self), update_self, update_self]
      rfl
    exact integral_eq ξ (fun q ↦ S (update (fun i : ℕ ↦ ↑(y i)) (k + 1) q))
      ((continuous_unfoldStage ..).mul hz'.continuous) h_fix
      (integrable_unfoldStage_mul ϑ t φ ξ y _ Y₀ z') h_cut.mem_iff_smul_mem h_cover_ne_zero
      fun x _ ↦ h_step x

/-! ### The tensor `φ_ξ` and the seesaw identity -/

end Unfolding

end New.Data

end SeesawTheorem

end
end GRHReadable
end


