-- Prove2me | Definitions.hex_a3.hex_b9.Def_GRHReadableT064
-- name    : GRHReadableT064
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:21:40.906936+00:00
-- url     : https://prove2.me/theorems/a3b9aba3-ff23-5f25-ab5e-a28d3098a548
-- title:
--   Definitions bundle GRHReadableT064 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 114 declarations of that development: 8 definitions, 5 inductive types or structures, 3 instances and 98 theorems. The definitions and types are `GRHReadable.New.CoordChange.realMap`, `GRHReadable.New.CoordChange.starCoordEquiv`, `GRHReadable.New.DiscreteSeries.IsEigenDirection`, `GRHReadable.New.FockDualPair.IsJointHighest`, `GRHReadable.New.FockDualPair.IsLaplaceHarmonic`, `GRHReadable.New.FockDualPair.IsPreJointHarmonic`, `GRHReadable.New.FockDualPair.matchingPoint`, `GRHReadable.New.IsJointHarmonic`, `GRHReadable.New.IsMatch`, `GRHReadable.New.heckeSplit`, `GRHReadable.New.integralBelow`, `GRHReadable.New.maxCompactAt`, `GRHReadable.New.sphericalAt`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Reduction.MinkowskiTheorems`, `Lib.CM.FormalGroup.IntegralParameter`, `Lib.CM.Integrality.IntegralSections`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.DiscreteSeries.Theta.BlockRule`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.DiscreteSeries.Theta.FockJointHarmonics`, `Lib.General.Algebra.SeriesBounds`, `Lib.General.NumberTheory.CoefficientRings`, `Lib.Weil.Construction.ProductsAndTransport`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.MixedModel.SchwartzBruhat`, `Lib.Weil.Unramified.HeckeGL`, `Lib.Weil.Unramified.SplitHecke`, `New.UpperBound.Objects.InsertBlock`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049` and `GRHReadableT050` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT078`, `GRHReadableT079`, `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT083` and `GRHReadableT084`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049
import Definitions.hex_8d.hex_a4.Def_GRHReadableT050

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors

This file treats representations of the unitary group `New.U J` (the matrices g with gᴴJg = J) and
modules over `gl n` (`New.GlModule`), where `E_ab` acts by `New.GlModule.E`. Signs `ε : n → ℤˣ` fix
the compact subgroup `K`. They split `gl n` into 𝔨, spanned by the `E_ab` with `ε_a = ε_b`, and 𝔭,
spanned by the others. An integer vector `l` (a `New.HCParam ε`, read as 2λ) orders the indices, and
`E_ab` raises when `l_b < l_a`. For a symmetric relation r on the indices, `New.twoRho l r` is the
sum of the roots e_a − e_b with r(a, b) that are positive for this order. `New.GlModule.casimirK` is
the sum of `E_ab E_ba` over the pairs with `ε_a = ε_b`. For the constant sign it is the full Casimir
operator of `gl n`. κ_λ = |λ|² − |ρ|² is `New.HCParam.casimirValue l`, where ρ in this formula is
the half sum of the positive roots.

## Main definitions and results

* `New.GlModule`: a module over the Lie algebra of complex matrices; `New.GlModule.E` is the action
  of an elementary matrix, `New.GlModule.casimir` and `New.GlModule.casimirK` are Casimir operators.
* `New.IsUnitaryRep`: a representation on a normed space that is strongly continuous, of polynomial
  growth, and preserves a positive definite hermitian form.
* `New.IsDerivedAction`, `New.GlModule.IsCoeffMap`: the module is the derivative of a
  representation, or of a family of linear maps indexed by the group, along `New.expU` (the matrix
  exponential).
* `New.IsUnitaryCasimirGe`: the inner product is invariant, ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, and
  the full Casimir operator is bounded below by κ_λ.
* `New.HCParam.IsKHighest.casimirK_eq_smul`: if `l.HasGap g`, the Casimir operator of 𝔨 acts on a
  K-highest vector by `New.HCParam.casimirKValue`.
* `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`: if `l.HasGap g`, the inner product is
  invariant and the full Casimir operator is bounded below by κ_λ, a nonzero K-highest vector of
  weight Λ + ν gives Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³.

## Relation to the literature

Lowest K-type and Casimir value are known to determine a discrete series coefficient, via analytic
vectors. See `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`.
-/

noncomputable section

/-!
## Modules over gl_n and unitary representations of unitary groups

* `New.HCParam.IsKHighest`, `New.HCParam.rootCone`: `K`-highest vectors and the cone of positive
  roots.
-/

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

/-!
## Commutation relations and Casimir operators on the filtration

* `New.GlModule.casimirK_one_adTwist`: the full Casimir operator is unchanged by the twist
  `New.GlModule.adTwist`.
-/

namespace New.GlModule

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.SetLike _root_.Module _root_.Matrix.Module

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ρ : GlModule n M} {x y : M} {s : ℕ} {a b : n} {c : ℂ}

/-- The commutation relation of the matrix units on a vector: E_ab E_cd v is E_cd E_ab v plus E_ad v
if b = c, minus E_cb v if d = a. -/
theorem E_apply_E_apply (a b c d : n) (v : M) :
    ρ.E a b (ρ.E c d v) = ρ.E c d (ρ.E a b v) +
      ((if b = c then ρ.E a d else 0) v - (if d = a then ρ.E c b else 0) v) := by
  simp [ρ.apply_apply_eq_swap_add_bracket (single a b _), map_single_mul_single]

/-! ### The filtration generated by a vector -/

end New.GlModule

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.MinkowskiTheorems
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic Minkowski theorems and counts of rational points in boxes

This file proves Minkowski's first theorem and the upper bound in his second theorem over the
adeles, for the lattice attached to `y : GL n (𝔸 E)`. This lattice consists of the rational vectors
`ξ` with `y⁻¹ ξ` integral at the finite places, measured by `y⁻¹ ξ` at the infinite places. Here
`New.𝔸 E` is `ℂ ^ f × 𝔸f E` with `f = New.Core.numInfPlaces E`; here `[CMType E]` makes `E` a number
field whose infinite places are all complex, each place `w` with a chosen embedding `Φ w : E → ℂ`.
`New.toAdele` is the diagonal embedding, `New.ideleAbs` the adelic absolute value and `New.Ô` the
ring of integral finite adeles, and the unit box is `ball 0 1 ×ˢ Ô E` (sup norm) in each coordinate.

## Main definitions and results

* `New.minkowski_first`: a lower bound for the number of rational `ξ` with `y⁻¹ ξ` in the unit box.
* `New.Core.twoAtInfinity`, `New.Core.dyadicDiag`, `New.Core.profileBases`: the idele that is `2` at
  infinity, the diagonal matrices `D` of its powers, and the rational bases `Y` with `y⁻¹ Y D⁻¹` in
  a given set.
* `New.Core.frameLattice`, `New.Core.frameLength`: the lattice of `y` and the Euclidean length of
  `y⁻¹ ξ` at infinity.
* `New.Core.minkowski_second_theorem`: the second theorem. The lattice contains a basis of `E ^ n`
  for which `|det y|` times the product of the `2 f`-th powers of the lengths is bounded in terms of
  `f`, `n` and the discriminant. The proof takes successive minima and applies the first theorem to
  a box without nonzero lattice vectors.
* `New.exists_basis_frameLength_le_two_zpow`: a bound of the same kind, with a larger constant, for
  the lengths rounded up to powers `2 ^ x j`.
* `New.Core.encard_le_of_dyadic_box`: at most `C * 4 ^ (f * ∑ i, (x i)⁺)` rational vectors `ξ` have
  the vector of the `twoAtInfinity E ^ (-x i) * ξ i` in a given compact set.
* `New.Core.exists_eq_zero_of_zpow_mul_mem`: for a compact set `B` of adeles and all large `m`, no
  nonzero `a` in `E` has `twoAtInfinity E ^ m * a` in `B`.

Notions from other files:
* `New.ratVectors`: the image of `E ^ n` in `𝔸 E ^ n` under the diagonal embedding, as an additive
  subgroup.

## Relation to the literature

Part of a known result: Reduction theory, here the adelic Minkowski theorems. For Mahler-Godement
compactness and finite covolume see `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-! ## Minkowski's first theorem with multiplicity -/

/-! ## Minkowski's second theorem and counts of rational points in boxes -/

section MinkowskiSecond

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Prod _root_.Complex _root_.Int _root_.Finset.Int _root_.GRHReadable.Matrix _root_.Matrix _root_.Int.Matrix _root_.Real _root_.GRHReadable.Function _root_.Function _root_.Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

/-! ### Isometries, determinants and powers of two at infinity -/

variable {E}

/-- For natural exponents `x i`, all entries of the inverse of `dyadicDiag x` (the diagonal matrix
with entries `2 ^ x i` at the infinite places and `1` at the finite ones) have absolute value at
most `1` at the infinite places and lie in the ring `Ô E` of integral finite adeles. -/
lemma dyadicDiag_inv_mem (x : n → ℕ) :
    (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E))⁻¹.val ∈
      Set.matrix (closedBall (0 : InfinitePlace E → ℂ) 1 ×ˢ Ô E) := by
  simpa [dyadicDiag, diagonal_mem_matrix_iff, Pi.pow_def, twoAtInfinity, ← map_inv] using
    fun i ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (n := x i) (one_le_two (α := ℝ)))

/-! ### Successive minima -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

/-! ### Counting rational points -/

end New.Core

end MinkowskiSecond

/-! ## Rational elements scaled into a compact set of adeles -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.IntegralParameter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral series rings 𝔬[[T]], congruence parts of power series, a functional equation

Let `𝔬` (`New.valRingCp p`) be the valuation ring of `ℂ_[p]`, and let `𝔬[[X]]` be the range of the
inclusion `New.seriesToCp` into `ℂ_[p]⟦X⟧`. For a series `T = X + ⋯`, the file studies the ring
`𝔬[[T]]` of integral series in `T`. For the coordinate `y` of a CM curve, it shows that `𝔬[[y]]`
contains `x` and is stable under `d/dz`. It then treats the part of a series in the degrees of one
class mod `m`, and the integrality of the solutions of a functional equation `Y(π z) = π G(Y)`.

## Main definitions and results

* `New.IsSeriesGenerator A T`: the series `T = X + ⋯` generates `A`, that is, `A = 𝔬[[T]]`. Such a
  ring is closed under integral scalars. It is closed under `f ↦ f(a X)` when it contains `T(a X)`.
  Its elements whose constant term has norm `1` are invertible. Any series `f = X + ⋯` in `A`
  generates it too (`New.IsSeriesGenerator.of_mem`).
* `New.CMLattice.integralSeriesRing C`: the ring `𝔬[[y]]`. Here `y` (`New.CMLattice.translatedY`)
  and `x` (`New.CMLattice.translatedX`) are the coordinates of the CM curve `y² + a₁ x y = x³ + x`.
  `New.taylorVia ιₚ f` is the Taylor series of `f` at `0` with the p-adic place `ιₚ : ℂ →+* ℂ_[p]`
  applied to the coefficients.
* `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing`,
  `New.CMLattice.derivative_mem_integralSeriesRing`: `𝔬[[y]]` contains `x` and is stable under
  `d/dz`.
* `New.congruencePart_eq_sum`: for `m ≠ 0`, the part of a series in the degrees of one class mod `m`
  is a mean over the `m`-th roots of unity; `New.congruencePart_subst`: taking it commutes with the
  substitution of a series `T` with `T(0) = 0` that has only degrees `≡ 1` mod `m`.
* `New.exists_seriesToCp_eq_of_rescale_eq`: for `0 < |π| < 1`, `q > 1` and `E` integral of order at
  least two, a solution `Y = z + ⋯` of `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral, by induction
  on the degree (`New.mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow`), and `Y - Y ^ q ≡ z` modulo
  `π` (`New.C_dvd_sub_pow_sub_X_of_rescale_eq`).
* `New.dvd_coeff_sub_of_C_dvd_sub_pow_sub_X`: let `π` be a non-unit dividing `p` and `q > 1` a power
  of `p`. If `Y(0) = 0` and `Y - Y ^ q ≡ z` modulo `π`, then `Y ≡ ∑ z ^ q ^ j` modulo `π`.

Notions from other files:
* `New.CMLattice d`: a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`.
* `New.PrimeSevenModEight d`: the number `d` is a prime congruent to `7` modulo `8`.

## Relation to the literature

Known result: elementary facts on power series; the induction is that of the functional equation of
a Lubin–Tate group. Source: Lubin–Tate, Formal complex multiplication in local fields.

The statements on the CM curve use only that `a₁` is integral; `x ∈ 𝔬[[y]]` is Hensel's lemma for
the cubic.
-/

/-! ## Rings of integral series in a generating parameter -/

section IntegralParameter

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- Substituting `a X` in `f(T)` gives `f(T(a X))`, if `T(0) = 0`. -/
lemma rescale_subst {a : ℂ_[p]} {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    rescale a (f.subst T) = f.subst (rescale a T) := by
  rw [rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (.of_constantCoeff_zero' hT₀) (.of_constantCoeff_zero' (by simp))]

end New

end IntegralParameter

/-! ## Congruence parts and integral solutions of a functional equation -/

section SeriesParts

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {m r n : ℕ} {f T : ℂ_[p]⟦X⟧}

lemma seriesToCp_injective : Function.Injective (seriesToCp : (valRingCp p)⟦X⟧ → ℂ_[p]⟦X⟧) :=
  map_injective (valRingCp p).subtype Subtype.coe_injective

variable (p) in
/-- The ring of the power series whose coefficients in degrees below `n` are integral. -/
def integralBelow (n : ℕ) : Subring ℂ_[p]⟦X⟧ where
  carrier := {f : ℂ_[p]⟦X⟧ | ∀ k < n, coeff k f ∈ valRingCp p}
  zero_mem' k _ := by simp
  one_mem' k _ := by simp [coeff_one, apply_ite (· ∈ valRingCp p)]
  add_mem' hf hg k hk := by simpa using add_mem (hf k hk) (hg k hk)
  neg_mem' hf k hk := by simpa using hf k hk
  mul_mem' hf hg k hk := by
    rw [coeff_mul]
    refine sum_mem fun ⟨i, j⟩ hij ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact mul_mem (hf i (by omega)) (hg j (by omega))

lemma mem_integralBelow : f ∈ integralBelow p n ↔ ∀ k < n, ‖coeff k f‖ ≤ 1 := Iff.rfl

lemma X_mul_mem_integralBelow : X * f ∈ integralBelow p (n + 1) ↔ f ∈ integralBelow p n := by
  rw [mem_integralBelow, Nat.forall_lt_succ_left]
  simp [mem_integralBelow, coeff_succ_X_mul]

/-- For `T : ℂ_[p]⟦X⟧` and `n : ℕ`: if `T(0) = 0`, the coefficients of `T` in degrees below `n` have
norm at most one and `g` is a series over the valuation ring of `ℂ_[p]`, then the coefficients of
`g(T)` in degrees below `n` have norm at most one. -/
lemma subst_seriesToCp_mem_integralBelow (hT₀ : constantCoeff T = 0) (hT : T ∈ integralBelow p n)
    (g : (valRingCp p)⟦X⟧) : subst T (seriesToCp g) ∈ integralBelow p n := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero' hT₀)]
  exact finsum_induction (· ∈ valRingCp p) (zero_mem _) (fun _ _ ↦ add_mem)
    fun i ↦ mul_mem (SetLike.coe_mem (coeff i g)) (pow_mem hT i k hk)

lemma integralBelow_anti {k n : ℕ} (hkn : k ≤ n) : integralBelow p n ≤ integralBelow p k :=
  fun _ hf j hj ↦ hf j (hj.trans_le hkn)

lemma norm_pow_sub_one_eq_one {π : ℂ_[p]} (hπ : ‖π‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖π ^ n - 1‖ = 1 := by
  have h_lt : ‖π ^ n‖ < ‖(-1 : ℂ_[p])‖ := by simpa using pow_lt_one₀ (norm_nonneg π) hπ hn
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne,
    max_eq_right h_lt.le, norm_neg, norm_one]

/-- Let `0 < |π| < 1` and let `G = z + ⋯` be a series over the valuation ring of `ℂ_[p]`, which
`seriesToCp` maps to `ℂ_[p]⟦X⟧`. A series `Y = z + ⋯` with `Y(π z) = π G(Y)` has coefficients in
the valuation ring, that is, lies in the range of `seriesToCp`. -/
lemma mem_range_seriesToCp_of_rescale_eq {π : ℂ_[p]} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) {Y : ℂ_[p]⟦X⟧}
    (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1) {G : (valRingCp p)⟦X⟧} (hG : X ^ 2 ∣ G - X)
    (h_rescale : rescale π Y = π • subst Y (seriesToCp G)) : Y ∈ seriesToCp.range := by
  -- Induction on the degree: with `G = X + X ^ 2 H`, the equation in degree `n` expresses
  -- `(π ^ (n - 1) - 1) coeff n Y` by coefficients of lower degree, and `π ^ (n - 1) - 1` is a
  -- unit for `n ≥ 2`.
  obtain ⟨H : (valRingCp p)⟦X⟧, hH : G - X = X ^ 2 * H⟩ := hG
  obtain ⟨Y₁ : ℂ_[p]⟦X⟧, hY : Y = X * Y₁⟩ := X_dvd_iff.2 hY₀
  have hY_subst : HasSubst Y := .of_constantCoeff_zero' hY₀
  set R : ℂ_[p]⟦X⟧ := X * (X * (Y₁ ^ 2 * subst Y (seriesToCp H))) with hR
  have h_higher : subst Y (seriesToCp G) = Y + R := by
    have h_map : seriesToCp G = X + X ^ 2 * seriesToCp H := by
      simp [seriesToCp_eq_map, eq_add_of_sub_eq' hH]
    rw [h_map, subst_add hY_subst, subst_mul hY_subst, subst_pow hY_subst, subst_X hY_subst, hR]
    linear_combination (Y + X * Y₁) * subst Y (seriesToCp H) * hY
  suffices h_below : ∀ n : ℕ, Y ∈ integralBelow p (n + 2) from
    mem_range_seriesToCp.2 fun n ↦ mem_integralBelow.1 (h_below n) n (by omega)
  intro n
  induction n with
  | zero =>
    rw [mem_integralBelow, Nat.forall_lt_succ_left, Nat.forall_lt_succ_left]
    simp [hY₀, hY₁]
  | succ n ih =>
    -- The higher terms involve in degree `n + 2` only coefficients of `Y` of lower degree.
    have h_rest : R ∈ integralBelow p (n + 3) := by
      have hY₁_below : Y₁ ∈ integralBelow p (n + 1) := by rwa [← X_mul_mem_integralBelow, ← hY]
      rw [hR, X_mul_mem_integralBelow, X_mul_mem_integralBelow]
      exact mul_mem (pow_mem hY₁_below 2)
        (integralBelow_anti (by omega) (subst_seriesToCp_mem_integralBelow hY₀ ih H))
    have h_coeff : (π ^ (n + 1) - 1) * coeff (n + 2) Y = coeff (n + 2) R := by
      have h_eq : π ^ (n + 2) * coeff (n + 2) Y = π * (coeff (n + 2) Y + coeff (n + 2) R) := by
        rw [← map_add, ← h_higher, ← coeff_rescale, h_rescale, coeff_smul, smul_eq_mul]
      exact mul_left_cancel₀ hπ₀ (by linear_combination h_eq)
    have h_norm : ‖coeff (n + 2) Y‖ = ‖coeff (n + 2) R‖ := by
      rw [← h_coeff, norm_mul, norm_pow_sub_one_eq_one hπ n.succ_ne_zero, one_mul]
    rw [mem_integralBelow, Nat.forall_lt_succ_right, h_norm]
    exact ⟨mem_integralBelow.1 ih, mem_integralBelow.1 h_rest (n + 2) (by omega)⟩

/-- Let `m ≠ 0` and let `π ≠ 0` lie in the valuation ring `𝔬` of `ℂ_[p]`. Let
`g = π z + b₁ z ^ (1 + m) + ∑_{i ≥ 2} bᵢ z ^ (1 + i m)` have coefficients in `𝔬`, with `b₁` a unit,
and let `ϖ ^ m = -π / b₁`. Then `g(ϖ z) = ϖ π (z - z ^ (1 + m) + π E)` for an integral series `E`
of order at least two. -/
lemma exists_rescale_eq_smul_X_sub_X_pow {m : ℕ} (hm : m ≠ 0) {π : valRingCp p} (hπ₀ : π ≠ 0)
    {g : (valRingCp p)⟦X⟧} (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * m)
    (hg₁ : coeff 1 g = π) {b₁ : (valRingCp p)ˣ} (hb₁ : coeff (1 + m) g = b₁) {ϖ : ℂ_[p]}
    (hϖ : ϖ ^ m = (π * -b₁⁻¹ : valRingCp p)) :
    ∃ E : (valRingCp p)⟦X⟧,
      X ^ 2 ∣ E ∧
      rescale ϖ (seriesToCp g) = (ϖ * π) • seriesToCp (X - X ^ (1 + m) + C π * E) := by
  -- The coefficient of `E` in degree `1 + i m`, `i ≥ 2`, is `bᵢ (-b₁) ^ (-i) π ^ (i - 2)`.
  let E : (valRingCp p)⟦X⟧ := mk fun n : ℕ ↦ if 1 + m < n then
    coeff n g * (-b₁⁻¹) ^ ((n - 1) / m) * π ^ ((n - 1) / m - 2) else 0
  refine ⟨E, X_pow_dvd_iff.2 fun n hn ↦ by rw [coeff_mk, ite_eq_right (by omega)], ext fun n ↦ ?_⟩
  -- In degree `n` the identity is an equation in `ℂ_[p]` between elements of `𝔬`.
  suffices h_coeff : ϖ ^ n * coeff n g = ϖ * π * ((if n = 1 then 1 else 0) -
      (if n = 1 + m then 1 else 0) + (π * coeff n E : valRingCp p)) by
    simp only [coeff_rescale, coeff_smul, coeff_seriesToCp, map_add, map_sub, coeff_X, coeff_X_pow,
      coeff_C_mul, smul_eq_mul]
    simpa [apply_ite (Subtype.val : valRingCp p → ℂ_[p])] using h_coeff
  rw [coeff_mk]
  by_cases hn : coeff n g = 0
  · have hn₁ : n ≠ 1 := fun h ↦ hπ₀ (by rw [← hg₁, ← h, hn])
    have hn₂ : n ≠ 1 + m := fun h ↦ b₁.ne_zero (by rw [← hb₁, ← h, hn])
    simp [hn, hn₁, hn₂]
  obtain ⟨i, rfl⟩ := h_degree n hn
  rw [pow_add, pow_mul', hϖ, Nat.add_sub_cancel_left, Nat.mul_div_cancel i hm.bot_lt]
  rcases i with _ | _ | i
  · -- Degree one.
    simp [hg₁, hm]
  · -- Degree `1 + m`.
    have h_inv : ((b₁⁻¹ : (valRingCp p)ˣ) : ℂ_[p]) * b₁ = 1 := mod_cast b₁.inv_mul
    simp [hb₁, hm, mul_assoc, h_inv]
  · -- Degree `1 + (i + 2) m`, the only degrees in which `E` can be nonzero.
    have h_lt : 1 + m < 1 + (i + 1 + 1) * m := by nlinarith [hm.bot_lt]
    simp [h_lt, hm]
    ring

/-- Let `π ≠ 0` be an element of a domain. If `Y = z + ⋯` and `Y(π z) = π W`, then `W ≡ z`
modulo `π`. -/
lemma C_dvd_sub_X_of_rescale_eq {R : Type*} [CommRing R] [IsDomain R] {π : R} (hπ₀ : π ≠ 0)
    {Y W : R⟦X⟧} (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale π Y = π • W) : C π ∣ W - X := by
  refine ⟨mk fun n : ℕ ↦ if 2 ≤ n then π ^ (n - 2) * coeff n Y else 0, ext fun n ↦ ?_⟩
  have h_coeff : π ^ n * coeff n Y = π * coeff n W := by
    rw [← coeff_rescale, h_rescale, coeff_smul, smul_eq_mul]
  apply mul_left_cancel₀ hπ₀
  rw [map_sub, mul_sub, ← h_coeff, coeff_C_mul, coeff_mk, coeff_X]
  rcases n with _ | _ | n <;> simp [hY₀, hY₁, pow_succ', mul_assoc]

/-- Let `π ≠ 0` be an element of a domain. If `S = z + ⋯` and
`S(π z) = π (S - S ^ q + π E(S))`, then `S - S ^ q ≡ z` modulo `π`. -/
lemma C_dvd_sub_pow_sub_X_of_rescale_eq {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ₀ : π ≠ 0) {q : ℕ} {E S : R⟦X⟧} (hS₀ : constantCoeff S = 0) (hS₁ : coeff 1 S = 1)
    (h_rescale : rescale π S = π • subst S (X - X ^ q + C π * E)) : C π ∣ S - S ^ q - X := by
  have hS : HasSubst S := .of_constantCoeff_zero' hS₀
  have h_dvd : C π ∣ S - S ^ q - X + C π * subst S E := by
    simpa only [subst_add hS, subst_sub hS, subst_pow hS, subst_mul hS, subst_X hS, subst_C,
      ← C.eq_def, add_sub_right_comm] using C_dvd_sub_X_of_rescale_eq hπ₀ hS₀ hS₁ h_rescale
  exact (dvd_add_left (dvd_mul_right (C π) (subst S E))).1 h_dvd

/-- Let `0 < |π| < 1`, `q > 1` and let `E` be integral of order at least two. A series `Y = z + ⋯`
with `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral. -/
lemma mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow {π : valRingCp p} (hπ₀ : π ≠ 0)
    (hπ : ‖(π : ℂ_[p])‖ < 1) {q : ℕ} (hq : 1 < q) {E : (valRingCp p)⟦X⟧} (hE : X ^ 2 ∣ E)
    {Y : ℂ_[p]⟦X⟧} (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale (π : ℂ_[p]) Y = (π : ℂ_[p]) • subst Y (seriesToCp (X - X ^ q + C π * E))) :
    Y ∈ seriesToCp.range := by
  have h_order : X ^ 2 ∣ X - X ^ q + C π * E - X := by
    rw [show X - X ^ q + C π * E - X = C π * E - X ^ q by ring]
    exact (hE.mul_left _).sub (pow_dvd_pow X hq)
  exact mem_range_seriesToCp_of_rescale_eq (mod_cast hπ₀) hπ hY₀ hY₁ h_order h_rescale

/-- Let `0 < |π| < 1`, `q > 1` and let `E` be integral of order at least two. A series `Y = z + ⋯`
with `Y(π z) / π = Y - Y ^ q + π E(Y)` comes from an integral series `S`, and `S - S ^ q ≡ z`
modulo `π`. -/
lemma exists_seriesToCp_eq_of_rescale_eq {π : valRingCp p} (hπ₀ : π ≠ 0) (hπ : ‖(π : ℂ_[p])‖ < 1)
    {q : ℕ} (hq : 1 < q) {E : (valRingCp p)⟦X⟧} (hE : X ^ 2 ∣ E) {Y : ℂ_[p]⟦X⟧}
    (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1)
    (h_rescale : rescale (π : ℂ_[p]) Y = (π : ℂ_[p]) • subst Y (seriesToCp (X - X ^ q + C π * E))) :
    ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = Y ∧ C π ∣ S - S ^ q - X := by
  obtain ⟨S, rfl⟩ : Y ∈ seriesToCp.range :=
    mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow hπ₀ hπ hq hE hY₀ hY₁ h_rescale
  have hS₀ : constantCoeff S = 0 := by simpa [constantCoeff_seriesToCp] using hY₀
  have hS₁ : coeff 1 S = 1 := by simpa [coeff_seriesToCp] using hY₁
  -- The functional equation descends to `𝔬[[X]]`.
  have h_int : rescale π S = π • subst S (X - X ^ q + C π * E) := seriesToCp_injective <| by
    rwa [seriesToCp_smul, map_subst (.of_constantCoeff_zero' hS₀), seriesToCp_eq_map, ← rescale_map]
  exact ⟨S, rfl, C_dvd_sub_pow_sub_X_of_rescale_eq hπ₀ hS₀ hS₁ h_int⟩

/-- In characteristic `p`, if `s - s ^ q = x` with `q = p ^ e`, then
`s = ∑_{l < B} x ^ q ^ l + s ^ q ^ B` for every `B`. -/
lemma eq_sum_pow_of_sub_pow_eq {R : Type*} [CommRing R] [CharP R p] {x s : R} {e : ℕ}
    (hs : s - s ^ p ^ e = x) (B : ℕ) : s = ∑ l ∈ range B, x ^ p ^ (e * l) + s ^ p ^ (e * B) := by
  -- The sum telescopes.
  have h_term (l : ℕ) : x ^ p ^ (e * l) = s ^ p ^ (e * l) - s ^ p ^ (e * (l + 1)) := by
    simp [← hs, sub_pow_char_pow, ← pow_mul, ← pow_add, mul_add, add_comm]
  simp [h_term, sum_range_sub' fun l ↦ s ^ p ^ (e * l)]

open scoped _root_.Classical in
/-- In prime characteristic `p`, let `q = p ^ e` with `e ≠ 0`. If `S(0) = 0` and `S - S ^ q = z`,
then `S = ∑ z ^ q ^ j`: the coefficient of degree `n` is `1` if `n` is a power of `q`, else `0`. -/
lemma coeff_eq_of_sub_pow_eq_X {R : Type*} [CommRing R] [CharP R p] {S : R⟦X⟧} {e : ℕ}
    (he : e ≠ 0) (hS₀ : constantCoeff S = 0) (hS : S - S ^ p ^ e = X) (n : ℕ) :
    coeff n S = if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 := by
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have hq : 1 < p ^ e := Nat.one_lt_pow he (Fact.out : p.Prime).one_lt
  have h_tail : coeff n (S ^ (p ^ e) ^ n) = 0 := coeff_of_lt_order n
    (lt_of_lt_of_le (mod_cast Nat.lt_pow_self hq) (le_order_pow_of_constantCoeff_eq_zero _ hS₀))
  have h_sum : coeff n S = ∑ l ∈ range n, if n = (p ^ e) ^ l then 1 else 0 := by
    conv_lhs => rw [eq_sum_pow_of_sub_pow_eq hS n]
    simp [pow_mul p e, coeff_X_pow, h_tail]
  rw [h_sum]
  split_ifs with hn
  · obtain ⟨j, rfl⟩ := hn
    simp [Nat.pow_right_inj hq, Nat.lt_pow_self hq]
  · exact sum_eq_zero fun l _ ↦ ite_eq_right fun hl ↦ hn ⟨l, hl⟩

open scoped _root_.Classical in
/-- If `π` is a non-unit that divides `p`, `q = p ^ e` with `e ≠ 0`, `S(0) = 0` and
`S - S ^ q ≡ z` modulo `π`, then `S ≡ ∑ z ^ q ^ j` modulo `π`. -/
lemma dvd_coeff_sub_of_C_dvd_sub_pow_sub_X {R : Type*} [CommRing R] {π : R} (hπ : ¬IsUnit π)
    (hπp : π ∣ p) {S : R⟦X⟧} {e : ℕ} (he : e ≠ 0) (hS₀ : constantCoeff S = 0)
    (hS : C π ∣ S - S ^ p ^ e - X) (n : ℕ) :
    π ∣ coeff n S - if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 := by
  -- Reduce modulo `π`: the quotient has characteristic `p`, where the equation determines `S`.
  let φ : R →+* R ⧸ Ideal.span {π} := Ideal.Quotient.mk (Ideal.span {π})
  have hφ {x : R} : φ x = 0 ↔ π ∣ x := Ideal.Quotient.eq_zero_iff_dvd π x
  have : Nontrivial (R ⧸ Ideal.span {π}) :=
    Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 hπ)
  have : CharP (R ⧸ Ideal.span {π}) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hφ.2 hπp)
  have h_map : S.map φ - S.map φ ^ p ^ e = X := by
    simpa [hφ.2 dvd_rfl, sub_eq_zero] using map_dvd (PowerSeries.map φ) hS
  have h_coeff : coeff n (S.map φ) = if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 :=
    coeff_eq_of_sub_pow_eq_X he (by simp [← coeff_zero_eq_constantCoeff_apply, hS₀]) h_map n
  rw [← hφ, map_sub, ← coeff_map, h_coeff, apply_ite φ, map_one, map_zero, sub_self]

end New

end SeriesParts
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IntegralSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The integrality principle in one variable

* `New.CMLattice.mem_span_monomialSection`: a section with integral torsion values is an integral
  combination of monomials; `New.CMLattice.exists_polynomial_of_even` treats even sections.
* `New.CMLattice.exists_taylorVia_eq_theta_pow_mul`: its Taylor series lies in `θ ^ m 𝒪[[y]]`.

Write the section as `θ ^ m (P₀(x) + y P₁(x))`, where `P₁ = 0` if the section is even, and
interpolate at the nodes `x(tᵢ)`, where `tᵢ = t / 2 ^ i` and `i ≥ 1`. The numbers `θ[tᵢ]`, `x'(tᵢ)`
and `x(tᵢ) - x(tⱼ)` for `i ≠ j` are units.

Notions from other files:

For a lattice `Λ = C.Λ` with a point `t = C.t` of order two modulo `Λ`:
* `θ` is the normalised twisted translate of the sigma function `σ` by `t`; it vanishes on `t + Λ`.
* `x = translatedX` is `℘(z + t) - ℘(t)` and `y = translatedY` is `(℘'(z + t) - a₁ x(z)) / 2`, where
  `a₁ = C.a₁` is a constant of `C` with `‖ιₚ a₁‖ ≤ 1`; off `t + Λ`,
  `x' ^ 2 = x (4 x ^ 2 + a₁ ^ 2 x + 4)`.
* `sections m` is the space of theta functions of degree `m`; the monomial of `(a, b, c)` is
  `θ ^ (a + 2 b + 3 c) x ^ b y ^ c` off `t + Λ`, with degree
  `monomialDeg (a, b, c) = a + 2 b + 3 c`, and `spanningExponents m` is the set of triples with
  `c ≤ 1` and `a + 2 b + 3 c = m`.
* The value `G[u]` is the value at `0` of the translate of `G` by `u`, twisted by the degree `m`
  (written `torsionValue m G u`); it is called a torsion value if `u` is a torsion point, and
  `HasIntegralValues` says that all torsion values have norm at most `1` in `ℂ_p`, under the ring
  homomorphism `ιₚ : ℂ →+* ℂ_[p]` fixed by the instance `PadicPlace p`.

## Relation to the literature

Known result: integral expansions of theta functions of CM elliptic curves, at ordinary primes
`p ≥ 5`. Here `p` is arbitrary, but `d` is a prime congruent to `7` modulo `8`. Source: Bannai and
Kobayashi, Algebraic theta functions and the p-adic interpolation of Eisenstein-Kronecker numbers,
Duke Math. J. 153 (2010), 229-295, after Norman and Mazur–Tate.

Known result: for a lattice with complex multiplication, the value of the Siegel function at a
torsion point is a unit if two different prime ideals divide the annihilator of the point. Only the
points `t / 2 ^ i` are treated, by doubling. Source: Ramachandra and Robert; Kubert and Lang,
*Modular Units*.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {f : ℂ → ℂ} {m : ℕ}

/-! ### Sections as polynomials in `x` and `y` -/

/-- If `P` has degree at most `m / 2`, then `θ ^ m P(x)`, with `x = translatedX`, is the
combination of the monomials of `(m - 2 i, i, 0)`, `i ≤ m / 2`, with the coefficients of `P`, off
`t + Λ`. -/
lemma theta_pow_mul_eval_eq_sum_range {P : Polynomial ℂ} (hP : 2 * P.natDegree ≤ m) {z : ℂ}
    (hz : z + C.t ∉ C.Λ) :
    C.θ z ^ m * P.eval (C.translatedX z) =
      ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i * C.monomialSection (m - 2 * i, i, 0) z := by
  rw [Polynomial.eval_eq_sum_range' (n := m / 2 + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [C.monomialSection_eq _ z hz, show monomialDeg (m - 2 * i, i, 0) = m by grind]
  ring

/-- If `f = θ ^ m P(x)` off `t + Λ`, with `x = translatedX`, then the same identity holds for the
Taylor series at `0`, with `ιₚ` applied to the coefficients. -/
lemma taylorVia_eq_of_eq_theta_pow_mul_eval {P : Polynomial ℂ}
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * P.eval (C.translatedX z)) :
    taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * (P.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by
  have h_eval : map ιₚ (P.aeval (taylorAtZero C.translatedX)) =
      (P.map ιₚ).aeval (taylorVia ιₚ C.translatedX) :=
    Polynomial.map_aeval_eq_aeval_map (RingHom.ext fun c ↦ (map_C ιₚ c).symm) P _
  simp (disch := fun_prop) only [taylorVia, C.taylorAtZero_congr h_eq, taylorAtZero_mul,
    taylorAtZero_pow, taylorAtZero_eval, map_mul, map_pow, h_eval]

/-! ### Units at the points `t / 2 ^ i`

The lemmas of this part prove the case of the theorem on Siegel units (Ramachandra, Robert) that is
used. The proof follows the pair `w(u) = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` of elements of `ℂ_p`, that is
`squarePair u`, under doubling. -/

/-! ### Interpolation and the integrality principle -/

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock space oscillator actions, joint harmonics and Fischer decomposition

This file treats polynomials in the variables of `T : New.FockDualPair`, indexed by rows `r : R` and
columns `c : C`. It defines the oscillator action `New.FockDualPair.oscRows` of `gl R` on the rows.
It also defines matched parameters and joint harmonics for the theta correspondence of
`U(ε) × U(ε')`, and proves that these notions are symmetric under `New.FockDualPair.swap`. A
Fischer-type analysis of orthogonal complements in bounded degree gives criteria for the Laplacians
to vanish.

## Main definitions and results

* `New.FockDualPair`, `New.FockDualPair.swap`: the data of the dual pair, and the data with
  `globalSign` negated and rows and columns exchanged.
* `New.FockDualPair.oscRows`: the action of `gl R` on the rows. The action of `gl C` on the columns
  is `oscRows` of `swap`, and its matrix units are given by `New.FockDualPair.swap_oscRows_E`.
* `New.FockDualPair.IsMatchedPair`, `New.IsMatch`: when the parameters `l = 2λ` and `l' = 2λ'`
  correspond.
* `New.FockDualPair.IsTermwiseHarmonic`, `New.IsJointHarmonic`: termwise harmonic polynomials, and
  joint harmonics that are highest for the lowest `K`-types `l.lowestKType` and `l'.lowestKType`.
  The signs `ε` and `ε'` are carried by the types of `l` and `l'`.
* `New.Fischer.fockLaplacian_eq_zero`, `New.Fischer.isLaplaceHarmonic_of_isKHighest`: criteria for
  the Laplacians `New.FockDualPair.fockLaplacian` to vanish.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.fockPairing`: the bilinear form `⟨P, Q⟩ = P(∂)Q(0)` on polynomials, for which monomials are
  orthogonal and `⟨x^d, x^d⟩ = d!`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

namespace New

/-!
## Oscillator actions, matched parameters and joint harmonics

`New.Fock.glOp η a b` is `raiseOp η a * lowerOp η b`, and `New.Fock.raiseOp η a` and
`New.Fock.lowerOp η a` are `X a` and `∂ a` if `η a = 1`, and `-∂ a` and `X a` otherwise.
-/

section OscillatorDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Fock _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.GlModule

variable {R C ι : Type} [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype ι]

/-- The canonical commutation relations of the Fock model for the signs `η`: raising operators
commute, lowering operators commute, and the commutator of `lowerOp η a` with `raiseOp η b` is
`δ_ab`. -/
theorem Fock.canonical_commutation (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    raiseOp η a (raiseOp η b P) = raiseOp η b (raiseOp η a P) ∧
      lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) ∧
      lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + if a = b then P else 0 :=
  ⟨raiseOp_comm η a b P, lowerOp_comm η a b P, lowerOp_raiseOp η a b P⟩

/-! ### Dual pair data and signs of the variables -/

variable [Fintype R]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε')
  (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype ι] in
theorem swap_swap : T.swap.swap = T := by
  simp only [swap, neg_neg]
  rfl

/-! ### Vacuum weight, the row action, Laplacians and polarisation -/

section

omit [Fintype ι]

/-! ### Matching parameters and joint harmonics -/

/-- `Φ` is killed by the Laplacians of the rows: for `ε a ≠ ε b`, the sum of `∂_{a c} ∂_{b c} Φ`
over the columns `c` where the variable `(a, c)` has sign `-1` is zero. -/
def IsLaplaceHarmonic : Prop := ∀ a b : R, ε a ≠ ε b → T.fockLaplacian a b Φ = 0

/-- `Φ` is not zero, killed by the compact raising operators of the columns (in the order of `l'`),
`K`-highest of weight `l.lowestKType` for the action on the rows, and killed by the Laplacians of
both sides. The last condition is weaker than `New.FockDualPair.IsTermwiseHarmonic` for both sides;
uniqueness is proved in this wider class, as Howe's argument needs it there. -/
structure IsPreJointHarmonic : Prop where
  /-- `Φ` is not zero. -/
  ne_zero : Φ ≠ 0
  /-- The compact raising operators of the column action, in the order of `l'`, kill `Φ`. -/
  isCompactPrimitive_cols : T.swap.oscRows.IsCompactPrimitive l' Φ
  /-- The Laplacians of the rows kill `Φ`. -/
  isLaplaceHarmonic : T.IsLaplaceHarmonic Φ
  /-- `Φ` is `K`-highest for the row action, with the lowest `K`-type of `l` as weight. -/
  isKHighest_rows : l.IsKHighest T.oscRows l.lowestKType Φ
  /-- The Laplacians of the columns kill `Φ`. -/
  isLaplaceHarmonic_swap : T.swap.IsLaplaceHarmonic Φ

/-- `Φ` is not zero, termwise harmonic for both sides, and `K`-highest of weight `ν` for the action
on the rows and of weight `ν'` for the action on the columns. -/
structure IsJointHighest (ν : R → ℤ) (ν' : C → ℤ) : Prop where
  /-- `Φ` is not zero. -/
  ne_zero : Φ ≠ 0
  /-- `Φ` is `K`-highest of weight `ν'` for the column action, in the order of `l'`. -/
  isKHighest_cols : l'.IsKHighest T.swap.oscRows ν' Φ
  /-- No monomial of `Φ` contains two variables of one column from rows of opposite signs. -/
  isTermwiseHarmonic : T.IsTermwiseHarmonic Φ
  /-- `Φ` is `K`-highest of weight `ν` for the row action, in the order of `l`. -/
  isKHighest_rows : l.IsKHighest T.oscRows ν Φ
  /-- No monomial of `Φ` contains two variables of one row from columns of opposite signs. -/
  isTermwiseHarmonic_swap : T.swap.IsTermwiseHarmonic Φ

end

end FockDualPair

export FockDualPair (vacuumWeight oscRowsUnit oscRows oscRows_E fockLaplacian polarisation
  IsMatchedPair IsTermwiseHarmonic swap_oscRows_E)

/-- The parameters `l = 2λ`, `l' = 2λ'` match. With `n = card R` and `n' = card C`, both have gap
`500 (n + n')³`. Put `ξ r = λ r - γ + n' / 2` and `ξ' c = λ' c - γ' + n / 2`; a pair `(r, c)` is
matched if `ξ r = -ξ' c` and `σ * ε r * ε' c * ξ r > |n - n'| / 2`. Each row is matched or has
`|ξ r| < (n - n') / 2`, and each column is matched or has `|ξ' c| < (n' - n) / 2`. So the matched
entries are the common ones and the others form the block; `New.isBlockRule_iff_isMatch` proves that
this is the block rule. -/
structure IsMatch : Prop where
  /-- The row parameter `l` has gap `500 (n + n')³`, where `n = card R` and `n' = card C`. -/
  hasGap_row : l.HasGap (500 * (Fintype.card R + Fintype.card C) ^ 3)
  /-- The column parameter `l'` has the same gap `500 (n' + n)³`. -/
  hasGap_column : l'.HasGap (500 * (Fintype.card C + Fintype.card R) ^ 3)
  /-- Every row `r` is matched with a column, or `|l r - 2γ + n'| < n - n'`. -/
  left (r : R) :
    (∃ c : C, T.IsMatchedPair l l' r c) ∨ |T.centredParam l r| < Fintype.card R - Fintype.card C
  /-- Every column `c` is matched with a row, or `|l' c - 2γ' + n| < n' - n`. -/
  right (c : C) :
    (∃ r : R, T.IsMatchedPair l l' r c) ∨
      |T.swap.centredParam l' c| < Fintype.card C - Fintype.card R

/-- `Φ` is a joint harmonic: `l` and `l'` match, and `Φ ≠ 0` is `K`-highest for the row and column
actions, of the weights of the two lowest `K`-types, and satisfies
`New.FockDualPair.IsTermwiseHarmonic` for `T` and for `T.swap`. -/
structure IsJointHarmonic : Prop extends IsMatch T l l' where
  /-- `Φ` is nonzero, termwise harmonic for both sides, and highest of weight `l.lowestKType` for
  the action on the rows and of weight `l'.lowestKType` for the action on the columns. -/
  isJointHighest : T.IsJointHighest l l' Φ l.lowestKType l'.lowestKType

end OscillatorDefs

/-!
## Swap symmetry, Laplacians and Fischer decomposition in Fock space

On polynomials `⟪P, Q⟫` is the Fischer inner product `fockPairing (conj P) Q`, for which `X i` is
adjoint to `∂_i`. For it, `New.Fischer.perpInDegree j G` is the orthogonal complement of `G` in
degree at most `j`.

* `New.Fischer.oscRows_E_eq_polarisation_sub`: the compact matrix units, expressed by polarisations
  and the vacuum weight `New.FockDualPair.vacuumWeight`.
-/

section FischerDecomposition

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.GRHReadable.New.Fock _root_.Submodule _root_.Int _root_.Finset.Int _root_.Complex _root_.ComplexOrder _root_.Pi _root_.Finset.Pi

section

variable {R C : Type} {ι : Type _} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {T : FockDualPair (R := R) (C := C) ε ε' ι}

/-- If row `r` is matched with column `c` for `T`, then `c` is matched with `r` for `T.swap`, the
data with rows and columns exchanged and the sign `σ` negated. -/
theorem FockDualPair.IsMatchedPair.swap {l' : HCParam ε'} {l : HCParam ε} {r : R} {c : C}
    (hrc : T.IsMatchedPair l l' r c) : T.swap.IsMatchedPair l' l c r := by
  obtain ⟨h_param, h_large⟩ := hrc
  -- Both the sign of the variable and the centred parameter change sign.
  have h_sign : (T.swap.varSign (c, r) : ℤ) = -T.varSign (r, c) := by
    simp [pairSign, mul_right_comm]
  have h_neg : T.swap.centredParam l' c = -T.centredParam l r := by rw [h_param, neg_neg]
  exact ⟨by rwa [T.swap_swap], by rwa [abs_sub_comm, h_sign, h_neg, neg_mul_neg]⟩

/-- The matching of parameters is symmetric: if `l` and `l'` match for `T`, then `l'` and `l` match
for `T.swap`, the data with rows and columns exchanged and the sign `σ` negated. -/
theorem IsMatch.swap {l' : HCParam ε'} {l : HCParam ε} (hm : IsMatch T l l') :
    IsMatch T.swap l' l where
  hasGap_row := hm.hasGap_column
  hasGap_column := hm.hasGap_row
  left c := (hm.right c).imp_left fun ⟨r, hrc⟩ ↦ ⟨r, hrc.swap⟩
  right r := by simpa only [T.swap_swap] using (hm.left r).imp_left fun ⟨c, hrc⟩ ↦ ⟨c, hrc.swap⟩

variable [DecidableEq R] [DecidableEq C]

namespace Fischer

/-- For rows `a`, `b` of equal sign, the matrix unit `E a b` of the row action sends `P` to the
polarisation `∑ X_ac ∂_bc P` over the columns `c` where `(b, c)` has sign `1`, minus `∑ X_bc ∂_ac P`
over those where it has sign `-1`, plus `T.vacuumWeight (ε a)` (the weight by which `E a a` acts on
the constant `1`) times `P` if `a = b`. -/
theorem oscRows_E_eq_polarisation_sub {a b : R} {P : MvPolynomial ι ℂ} (hab : ε a = ε b) :
    T.oscRows.E a b P =
      T.polarisation P a b 1 - T.polarisation P b a (-1) +
        (if a = b then (T.vacuumWeight (ε a) : ℂ) else 0) • P := by
  classical
  -- A column of sign `1` gives `X_a ∂_b` and one of sign `-1` gives `-∂_a X_b = -X_b ∂_a - δ_ab`.
  have h_sign (c : C) : T.varSign (a, c) = T.varSign (b, c) := by simp [pairSign, hab]
  have h_term (c : C) : glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) P =
      if T.varSign (b, c) = 1 then X (T.varEquiv (a, c)) * _root_.MvPolynomial.pderiv (T.varEquiv (b, c)) P
      else -(X (T.varEquiv (b, c)) * _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) P) - if a = b then P else 0 := by
    split_ifs with h h_eq <;>
      simp [glOp, raiseOp, lowerOp, *]; ring
  simp [oscRows_E, oscRowsUnit, hab, h_term, h_sign, sum_ite, polarisation, vacuumWeight,
    pairSign, units_ne_iff_eq_neg, sum_sub_distrib, DFunLike.ite_apply]
  split_ifs <;> simp [Algebra.smul_def] <;> ring

/-! ### Degree filtration and vanishing of the Laplacians -/

end Fischer

end

end FischerDecomposition

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.BlockRule
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The block rule for corresponding parameters

The block rule compares two discrete series parameters at one place through their shifted entries.
This file proves that it is equivalent to matching for the oscillator pair, that it is kept by a
swap, a negation and a shift, and gives its form for a pair with one character. In the code all
entries are doubled, so that they are integers.

Notions from other files:
* `HCParam s`: an integer vector l = 2λ indexed by the domain of the signs s; `toHCParam s l` is l
  read as such a vector.
* `HasGap h`: the entries of l are distinct, of the parity of n − 1 for n entries, and those of
  opposite signs differ by at least 2h.
* `FockDualPair.std t s γ δ`: the oscillator pair with rows for the signs t, columns for the signs
  s, row shift γ and column shift δ + n' for n' rows (the constants added on the diagonal).
* `IsMatch`: both parameters have gap 500(n+n')³ and each row and each column is either matched,
  with a sign condition, or lies in the central range left by the difference of the ranks.
* `centredParam`: the entry of a row less twice the row shift, plus the number of columns; `swap`
  exchanges rows and columns.
* `IsMatchedPair`: the centred entries of a row and a column are opposite, and their signs times the
  centred row entry exceed the absolute difference of the ranks.

## Relation to the literature

Known result: the shape of the theta correspondence of discrete series parameters. Only statements
about the parameters, as integer vectors, are proved here. Sources: J.-S. Li, Theta lifting for
unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); A. Paul, First occurrence
for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999), 636–657.
-/

noncomputable section

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

section BlockRule
variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

omit [Fintype n] in
/-- The centred column parameter of −λ for the oscillator pair is minus the shifted entry. -/
lemma centredParam_swap_std (c : n) :
    (FockDualPair.std t s γ (-γ')).swap.centredParam (-l) c =
      -shiftedEntry γ' (card n') l c := by
  simp only [shiftedEntry, FockDualPair.centredParam, Pi.neg_apply]
  ring

/-- For the oscillator pair with rows for T and columns for S, a row r of λ' and a column c of −λ
are matched if and only if the doubled shifted entries agree and t_r s_c times them exceeds
|n'−n|. -/
lemma isMatchedPair_std_iff (r : n') (c : n) :
    IsMatchedPair (.std t s γ (-γ')) l' (-l) r c ↔
      shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
        |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by
  rw [IsMatchedPair, centredParam_swap_std, neg_neg]
  simp [FockDualPair.centredParam, pairSign, shiftedEntry]

/-- λ' and −λ match for the oscillator pair (`IsMatch`) if and only if both have gap 500(n+n')³,
each doubled shifted entry of λ' is matched with one of λ or has modulus below n'−n, and each
doubled shifted entry of λ is matched with one of λ' or has modulus below n−n'. -/
lemma isMatch_std_iff :
    IsMatch (.std t s γ (-γ')) l' (-l) ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      (∀ r : n', (∃ c : n, shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ (card n) l' r| < (card n' : ℤ) - card n) ∧
      ∀ c : n, (∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ' (card n') l c| < (card n : ℤ) - card n' := by
  have hrow (r : n') : FockDualPair.centredParam (.std t s γ (-γ')) l' r =
      shiftedEntry γ (card n) l' r := rfl
  constructor
  · intro h
    exact ⟨by simpa [neg_neg, add_comm] using h.hasGap_column.neg,
      by simpa [add_comm] using h.hasGap_row,
      fun r ↦ by simpa only [isMatchedPair_std_iff, hrow] using h.left r,
      fun c ↦ by simpa only [isMatchedPair_std_iff, centredParam_swap_std, abs_neg] using h.right c⟩
  · intro ⟨hgap, hgap', hrows, hcols⟩
    exact ⟨by simpa [add_comm] using hgap', by simpa [add_comm] using hgap.neg,
      fun r ↦ by simpa only [isMatchedPair_std_iff, hrow] using hrows r,
      fun c ↦ by simpa only [isMatchedPair_std_iff, centredParam_swap_std, abs_neg] using hcols c⟩

/-- If λ', −λ match for the oscillator pair of (T, S), then λ, −λ' match for that of (S, T). -/
lemma IsMatch.std_symm (h : IsMatch (.std t s γ (-γ')) l' (-l)) :
    IsMatch (.std s t γ' (-γ)) l (-l') := by
  obtain ⟨hgap, hgap', hrows, hcols⟩ := isMatch_std_iff.1 h
  refine isMatch_std_iff.2 ⟨by simpa [add_comm] using hgap', by simpa [add_comm] using hgap,
    fun c ↦ (hcols c).imp_left ?_, fun r ↦ (hrows r).imp_left ?_⟩
  · rintro ⟨r, heq, hlt⟩
    exact ⟨r, heq.symm, by rwa [abs_sub_comm, mul_comm (s c), ← heq]⟩
  · rintro ⟨c, heq, hlt⟩
    exact ⟨c, heq.symm, by rwa [abs_sub_comm, mul_comm (s c), ← heq]⟩

/-- If n ≤ n' and λ', −λ match for the oscillator pair, then each column c is matched with a row r:
the doubled shifted entries agree, and t_r s_c times them exceeds n'−n. -/
lemma IsMatch.exists_row_of_le (h : IsMatch (.std t s γ (-γ')) l' (-l)) (hle : card n ≤ card n')
    (c : n) :
    ∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
      |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by
  obtain ⟨-, -, -, hcols⟩ := isMatch_std_iff.1 h
  have hdiff : (card n : ℤ) - card n' ≤ 0 := by omega
  exact (hcols c).resolve_right (hdiff.trans (abs_nonneg _)).not_gt

/-- The case n ≤ n' of `isBlockRule_iff_isMatch`: the block rule holds if and only if λ' and −λ
match for the oscillator pair with rows for T and columns for S. -/
lemma isBlockRule_iff_isMatch_of_le (hle : card n ≤ card n') :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hdiff : (card n' : ℤ) - card n = d := by omega
  constructor
  · intro h
    have hentries : univ.image (shiftedEntry γ (card n) l') =
        univ.image (shiftedEntry γ' (card n') l) ∪ doubledBlock d := by
      simpa [hd] using h.entries_of_le hle
    obtain ⟨hrows, hcols⟩ :=
      exists_matched_of_entries_eq hd (shiftedEntry_injective h.hasGap_left _)
        (shiftedEntry_injective h.hasGap_right _) (even_shiftedEntry_add_sub_one h.hasGap_right hd)
        hentries h.sign_of_pos h.sign_of_neg
    exact isMatch_std_iff.2 ⟨h.hasGap_left, h.hasGap_right, fun r ↦ by simpa [hdiff] using hrows r,
      fun c ↦ Or.inl (by simpa [hdiff] using hcols c)⟩
  · intro h
    obtain ⟨hgap, hgap', hrows, -⟩ := isMatch_std_iff.1 h
    obtain ⟨hentries, hpos, hneg⟩ :=
      entries_eq_of_exists_matched hd (shiftedEntry_injective hgap' _)
        (even_shiftedEntry_add_sub_one hgap' hd) (fun r ↦ by simpa [hdiff] using hrows r)
        (fun c ↦ by simpa [hdiff] using h.exists_row_of_le hle c)
    refine ⟨hgap, hgap', fun _ ↦ by simpa [hd] using hentries, fun hge ↦ ?_, hpos, hneg⟩
    -- For equal ranks the block is empty.
    have hzero : d = 0 := by omega
    simpa [hzero, Nat.sub_eq_zero_of_le hle, doubledBlock] using hentries.symm

/-- Parameters λ, λ' on (S, T) satisfy the block rule for γ, γ' if and only if λ', −λ match for the
oscillator pair with rows for T and columns for S. -/
theorem isBlockRule_iff_isMatch :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by
  -- Both sides are symmetric in the two spaces.
  rcases le_total (card n) (card n') with hle | hge
  · exact isBlockRule_iff_isMatch_of_le hle
  · exact ⟨fun h ↦ ((isBlockRule_iff_isMatch_of_le hge).1 h.symm).std_symm,
      fun h ↦ ((isBlockRule_iff_isMatch_of_le hge).2 h.std_symm).symm⟩

/-- If the block rule holds with n ≤ n', no shifted entry of λ is zero: it is matched with one of
λ', and a matched entry is nonzero. -/
lemma IsBlockRule.shiftedEntry_ne_zero (h : IsBlockRule γ γ' l l') (hle : card n ≤ card n')
    (c : n) : shiftedEntry γ' (card n') l c ≠ 0 := by
  intro hzero
  obtain ⟨r, hr, hlt⟩ := (isBlockRule_iff_isMatch.1 h).exists_row_of_le hle c
  rw [hr, hzero, mul_zero] at hlt
  exact (abs_nonneg _).not_gt hlt

/-- The block rule for n ≤ n', recentred at an integer e, with offsets p = n − 2γ + 2e and
p' = n' − 2γ' + 2e: both parameters have gap 500(n+n')³, the entries l' + p are the l + p'
together with the doubled entries of the block e + [n'−n], and where an l c + p' equals an
l' r + p, the signs of c and r differ exactly if this number is below 2e. -/
theorem isBlockRule_iff_of_offsets {e p p' : ℤ} (hle : card n ≤ card n')
    (hp : (card n : ℤ) - 2 * γ = p - 2 * e) (hp' : (card n' : ℤ) - 2 * γ' = p' - 2 * e) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + p) =
        univ.image (fun c : n ↦ l c + p') ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + p' = l' r + p → (s c ≠ t r ↔ l c + p' < 2 * e) := by
  have hrow (r : n') : l' r + p = 2 * e + shiftedEntry γ (card n) l' r := by grind [shiftedEntry]
  have hcol (c : n) : l c + p' = 2 * e + shiftedEntry γ' (card n') l c := by grind [shiftedEntry]
  have himage {ι : Type} [Fintype ι] (f : ι → ℤ) :
      univ.image (fun i : ι ↦ 2 * e + f i) = (univ.image f).image (fun x : ℤ ↦ 2 * e + x) :=
    Finset.image_image.symm
  -- After a translation by 2e these are the conditions on the shifted entries.
  simp only [hrow, hcol, himage, centredBlock, ← Finset.image_union, add_right_inj,
    add_lt_iff_neg_left, (Finset.image_injective (add_right_injective (2 * e))).eq_iff]
  constructor
  · intro h
    refine ⟨h.hasGap_left, h.hasGap_right, h.entries_of_le hle, fun c r heq ↦
      ⟨fun hne ↦ ?_, fun hlt ↦ Int.units_ne_iff_eq_neg.2 (h.sign_of_neg c r heq hlt)⟩⟩
    by_contra hnot
    exact hne (h.sign_of_pos c r heq ((not_lt.1 hnot).lt_of_ne' (h.shiftedEntry_ne_zero hle c)))
  · intro ⟨hgap, hgap', hentries, hsign⟩
    refine ⟨hgap, hgap', fun _ ↦ hentries, fun hge ↦ ?_,
      fun c r heq hc ↦ not_not.1 fun hne ↦ hc.not_gt ((hsign c r heq).1 hne),
      fun c r heq hc ↦ Int.units_ne_iff_eq_neg.1 ((hsign c r heq).2 hc)⟩
    simpa [le_antisymm hle hge, doubledBlock] using hentries.symm

/-- The block rule (`IsBlockRule`) for n ≤ n' when γ = e + ⌊n/2⌋ and γ' = e + ⌊n'/2⌋, as for
characters whose weights for spaces of ranks n, n' are e less the fractional parts of n/2, n'/2. It
holds iff four conditions hold. The doubled parameters l = 2λ, l' = 2λ' have gap 500(n+n')³
(distinct entries ≡ card − 1 mod 2, |λ i − λ j| ≥ gap when signs differ). The entries l' + (n mod 2)
are the l + (n' mod 2) together with `centredBlock e (n'−n)`, the doubled entries of the block of
length n'−n centred at e. A column c and a row r with a common entry have s c ≠ t r exactly if it is
below 2e. -/
theorem isBlockRule_iff_of_character {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + (card n : ℤ) / 2) (hγ' : γ' = e + (card n' : ℤ) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c + (card n' : ℤ) % 2) ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + (card n' : ℤ) % 2 = l' r + (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c + (card n' : ℤ) % 2 < 2 * e) :=
  isBlockRule_iff_of_offsets hle (by omega) (by omega)

/-- The block rule for n ≤ n' when γ = e + ⌈n/2⌉ and γ' = e + ⌈n'/2⌉, as for characters whose
weights for spaces of ranks n, n' are e plus the fractional parts of n/2, n'/2. It holds iff three
conditions hold. First, both parameters have gap 500(n+n')³. Second, the entries of l' − (n mod 2)
are those of l − (n' mod 2) together with those of `centredBlock e (n'−n)` = {2e + d−1, 2e + d−3, …,
2e + 1−d} for d = n'−n (the block e + [d], doubled). Third, whenever l_c − (n' mod 2) = l'_r − (n
mod 2), s_c ≠ t_r exactly if this common entry is below 2e. -/
theorem isBlockRule_iff_of_character_conj {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + ((card n : ℤ) + 1) / 2) (hγ' : γ' = e + ((card n' : ℤ) + 1) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r - (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c - (card n' : ℤ) % 2) ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c - (card n' : ℤ) % 2 = l' r - (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c - (card n' : ℤ) % 2 < 2 * e) := by
  have hp : (card n : ℤ) - 2 * γ = -((card n : ℤ) % 2) - 2 * e := by omega
  have hp' : (card n' : ℤ) - 2 * γ' = -((card n' : ℤ) % 2) - 2 * e := by omega
  simpa only [sub_eq_add_neg] using isBlockRule_iff_of_offsets (l := l) (l' := l') hle hp hp'

end BlockRule

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockJointHarmonics
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fischer end GRHReadable.New.Fischer
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.FockDualPair end GRHReadable.New.FockDualPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights of matched pairs and uniqueness of joint harmonics in Fock space

This file studies the weights of matched pairs of the parameters `l` and `l'` of a dual pair
`T : New.FockDualPair`. It proves that the joint harmonic is unique up to a scalar, and that one of
its two weights suffices for this. Here `New.FockDualPair.IsMatchedPair` says that row `r` is
matched with column `c`.

The proof of uniqueness has three steps.
* The weights relative to the vacuum: `New.IsMatch.relWeight_eq_neg`,
  `New.IsMatch.sign_mul_relWeight_nonneg`.
* Both polarisations in a raising operator kill a highest harmonic polynomial, and a row has
  variables of one sign: `New.DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive`,
  `New.DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive`.
* Such a polynomial does not vanish at the 0-1 matrix of the matching:
  `New.IsMatch.eval_matchingPoint_ne_zero`.

## Main definitions and results

* `New.IsMatch.unique`, `New.IsJointHarmonic.exists_eq_smul_of_row_weight`,
  `New.IsJointHarmonic.exists_eq_smul_of_column_weight`: the joint harmonic is unique up to a
  scalar, and one of its two weights suffices for this.
* `New.IsMatch.eval_matchingPoint_ne_zero`: a pre-joint harmonic does not vanish at the point
  `New.FockDualPair.matchingPoint`, the 0-1 matrix of the matching.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.FockDualPair.IsPreJointHarmonic`: `Φ ≠ 0` is killed by the compact raising operators of the
  columns and by the Laplacians of both sides, and is `K`-highest of weight `l.lowestKType` for
  rows.
* `New.FockDualPair.relWeight`: the entry in row `r` of the lowest `K`-type for `l`, minus the
  weight of the vacuum on a row of sign `ε r`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

section JointHarmonicUnique

open _root_.Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.New.Fischer _root_.GRHReadable.New.Fock _root_.Int _root_.Finset.Int _root_.Units _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.FockDualPair

/-! ### The weights of rows and columns relative to the vacuum -/

attribute [local grind .] _root_.GRHReadable.New.DiscreteSeries.int_unit_val_eq_one_or_neg_one
attribute [local grind .] _root_.GRHReadable.New.HCParam.HasGap.two_mul_relWeight
/-- If `l` and `l'` match, a row is matched with at most one column. -/
theorem IsMatch.col_eq_of_isMatchedPair (hm : IsMatch T l l') {r : R} {c d : C}
    (hc : T.IsMatchedPair l l' r c) (hd : T.IsMatchedPair l l' r d) : c = d := by
  grind [hm.hasGap_column.injective]

/-- If `l` and `l'` match, a column is matched with at most one row. -/
theorem IsMatch.row_eq_of_isMatchedPair (hm : IsMatch T l l') {a r : R} {c : C}
    (ha : T.IsMatchedPair l l' a c) (hr : T.IsMatchedPair l l' r c) : a = r := by
  grind [hm.hasGap_row.injective]

/-- Let `l`, `l'` match. Then `∑ c, G c ≤ ∑ r, F r`, provided that `G c ≤ F r` when row `r` is
matched with column `c`, that `0 ≤ F r` when the centred parameter `l r - 2γ + card C` is less than
`card R - card C` in absolute value, and that `G c ≤ 0` when `l' c - 2γ' + card R` is less than
`card C - card R` in absolute value. -/
theorem IsMatch.sum_cols_le_sum_rows (hm : IsMatch T l l') (F : R → ℤ) (G : C → ℤ)
    (h_matched : ∀ (r : R) (c : C), T.IsMatchedPair l l' r c → G c ≤ F r)
    (h_rows : ∀ r : R, |T.centredParam l r| < card R - card C → 0 ≤ F r)
    (h_cols : ∀ c : C, |T.swap.centredParam l' c| < card C - card R → G c ≤ 0) :
    ∑ c : C, G c ≤ ∑ r : R, F r := by
  -- The matching is a partial bijection. Compare both sides with the sum of `F r` over the matched
  -- pairs `(r, c)`.
  calc ∑ c : C, G c ≤ ∑ c : C, ∑ r : R, if T.IsMatchedPair l l' r c then F r else 0 := by
        gcongr with c
        obtain ⟨r, hr⟩ | h_free := hm.right c
        · rw [sum_eq_single_of_mem r (mem_univ r) fun a _ ha ↦
            ite_eq_right fun hac ↦ ha (hm.row_eq_of_isMatchedPair hac hr), ite_eq_left hr]
          exact h_matched r c hr
        · rw [sum_eq_zero fun r _ ↦ ite_eq_right (show ¬T.IsMatchedPair l l' r c by grind)]
          exact h_cols c h_free
    _ = ∑ r : R, ∑ c : C, if T.IsMatchedPair l l' r c then F r else 0 := sum_comm
    _ ≤ ∑ r : R, F r := by
        gcongr with r
        obtain ⟨c, hc⟩ | h_free := hm.left r
        · rw [sum_eq_single_of_mem c (mem_univ c) fun d _ hd ↦
            ite_eq_right fun hrd ↦ hd (hm.col_eq_of_isMatchedPair hrd hc), ite_eq_left hc]
        · rw [sum_eq_zero fun c _ ↦ ite_eq_right (show ¬T.IsMatchedPair l l' r c by grind)]
          exact h_rows r h_free

/-- Let `l`, `l'` match. If row `r` is matched with column `c`, then Λ_r − v_r = −(Λ'_c − v'_c),
where Λ, Λ' are the lowest `K`-types of `l`, `l'` and v, v' the weights of the vacuum `1` for the
row and the column action. -/
theorem IsMatch.relWeight_eq_neg (hm : IsMatch T l l') {r : R} {c : C}
    (hrc : T.IsMatchedPair l l' r c) :
    T.relWeight l r = -T.swap.relWeight l' c := by
  -- By `HasGap.two_mul_relWeight` the claim is `∑ d, G d = ∑ j, F j`. This holds
  -- termwise: matched terms agree and unmatched terms vanish, since by `hrc` the centred parameter
  -- of `r` is the negative of that of `c` and exceeds `|card R - card C|` in absolute value.
  let F (j : R) : ℤ := T.swap.varSign (c, j) - ε r * ε j * (l j - l r).sign
  let G (d : C) : ℤ := ε' c * ε' d * (l' d - l' c).sign - T.varSign (r, d)
  have matched (j : R) (d : C) (hjd : T.IsMatchedPair l l' j d) : G d = F j := by
    grind [pairSign, val_mul, Units.val_neg]
  have free_row (j : R) (hj : |T.centredParam l j| < card R - card C) : F j = 0 := by
    grind [pairSign, val_mul, Units.val_neg]
  have free_col (d : C) (hd : |T.swap.centredParam l' d| < card C - card R) : G d = 0 := by
    grind [pairSign, val_mul, Units.val_neg]
  have sum_eq : ∑ d : C, G d = ∑ j : R, F j :=
    le_antisymm
      (hm.sum_cols_le_sum_rows F G (fun j d hjd ↦ (matched j d hjd).le)
        (fun j hj ↦ (free_row j hj).ge) fun d hd ↦ (free_col d hd).le)
      (by simpa using hm.sum_cols_le_sum_rows (-F) (-G)
            (fun j d hjd ↦ neg_le_neg (matched j d hjd).ge)
            (fun j hj ↦ neg_nonneg.2 (free_row j hj).le) fun d hd ↦ neg_nonpos.2 (free_col d hd).ge)
  have param : l r - 2 * T.rowShift + card C = -(l' c - 2 * T.columnShift + card R) := hrc.1
  simp only [F, G, sum_sub_distrib] at sum_eq
  linarith [hm.hasGap_row.two_mul_relWeight (T := T) r,
    hm.hasGap_column.two_mul_relWeight (T := T.swap) c]

/-- Let `l`, `l'` match and let `s` be a sign. If `s` times the centred parameter
`l r - 2 * γ + card C` exceeds `card C - card R`, then `T.relWeight l r`, the weight of the lowest
`K`-type in row `r` relative to the vacuum, has the sign `s` or is zero. -/
theorem IsMatch.sign_mul_relWeight_nonneg (hm : IsMatch T l l') (r : R) (s : ℤˣ)
    (hr : card C - card R < (s : ℤ) * T.centredParam l r) :
    0 ≤ s * T.relWeight l r := by
  have inj : Function.Injective l := hm.hasGap_row.injective
  have parity (j : R) : Even (l j + card R - 1) := hm.hasGap_row.parity j
  have gap (i j : R) (hij : (ε i : ℤ) ≠ ε j) : 2 * card R ≤ |l i - l j| := by
    have hg : l.HasGap (card R) := hm.hasGap_row.mono (mod_cast by cases card R <;> lia)
    exact_mod_cast hg.gap i j fun h_eq ↦ hij (by rw [h_eq])
  -- The numbers `s * T.centredParam l j + card R - card C` are odd and distinct; write them as
  -- `2 * v j + 1`. At most `v r + 1` rows have `0 ≤ v j ≤ v r`.
  let v (j : R) : ℤ := (s * T.centredParam l j + card R - card C) / 2
  let S : Finset ℤ := Icc 0 (v r)
  have card_le : #{j : R | v j ∈ S} ≤ #S :=
    card_le_card_of_injOn v (fun j hj ↦ by simpa using hj) fun i _ j _ hij ↦ by grind
  specialize parity r

  -- Termwise comparison. Column terms are `≤ 0`, and row terms with `v j ∈ S` are `≥ 0`. For
  -- `v j ∉ S` a matched row has the term of its column, and an unmatched row is close to `r`, so
  -- `ε j = ε r` by `gap` and its term is `0`.
  let F (j : R) : ℤ := s * (ε r * ε j * (l j - l r).sign) + (if v j ∈ S then 2 else 0) - 1
  let G (c : C) : ℤ := s * T.varSign (r, c) - 1
  have matched (j : R) (c : C) (hjc : T.IsMatchedPair l l' j c) : G c ≤ F j := by
    have j_large : |(card R - card C : ℤ)| < T.globalSign * ε j * ε' c * T.centredParam l j := hjc.2
    have sign_rc : (T.varSign (r, c) : ℤ) = T.globalSign * ε r * ε' c := by simp [pairSign]
    grind
  have free_row (j : R) (hj : |T.centredParam l j| < card R - card C) : 0 ≤ F j := by
    grind [gap r j]
  have key : s * ∑ c : C, (T.varSign (r, c) : ℤ) ≤
      s * ∑ j : R, ε r * ε j * (l j - l r).sign + #{j : R | v j ∈ S} * 2 - card R + card C := by
    simpa [F, G, ← mul_sum, sum_ite, sum_add_distrib] using
      hm.sum_cols_le_sum_rows F G matched free_row fun c _ ↦ show G c ≤ 0 by grind
  have two_mul_eq : 2 * T.relWeight l r = l r + ∑ j : R, ε r * ε j * (l j - l r).sign -
      (2 * T.rowShift - (card C - ∑ c : C, (T.varSign (r, c) : ℤ))) :=
    hm.hasGap_row.two_mul_relWeight r
  -- Twice the right side of the goal is at least `2 * v r + 1 - 2 * #S = -1`.
  have lower_bound : 2 * v r + 1 - 2 * #S ≤ 2 * (s * T.relWeight l r) := by grind
  have card_S : (#S : ℤ) = v r + 1 := by grind [card_Icc]
  lia

/-! ### Highest harmonic polynomials

A compact raising operator `E a b` is the difference of two polarisations. -/

/-- Let `P` be killed by the compact raising operators of the rows for `l`, and let `ε a = ε b` and
`l b < l a`. Then the two polarisations whose difference is `E a b P` are equal: `∑ X_ac ∂_bc P`
over the columns `c` where `(b, c)` has sign `1`, and `∑ X_bc ∂_ac P` over those where it has sign
`-1`. -/
theorem DiscreteSeries.polarisation_one_eq_of_lt [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ}
    (h_prim : T.oscRows.IsCompactPrimitive l P) {a b : R} (hab : ε a = ε b) (h_lt : l b < l a) :
    T.polarisation P a b 1 = T.polarisation P b a (-1) := by
  have h_ne : a ≠ b := fun h ↦ h_lt.ne (congrArg l h.symm)
  have h_E : T.oscRows.E a b P = T.polarisation P a b 1 - T.polarisation P b a (-1) +
      (if a = b then (T.vacuumWeight (ε a) : ℂ) else 0) • P :=
    oscRows_E_eq_polarisation_sub hab
  rw [h_prim a b hab h_lt, ite_eq_right h_ne, zero_smul, add_zero] at h_E
  exact sub_eq_zero.1 h_E.symm

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns. For rows `a`, `b` of equal sign, the
polarisations `∑ X_bc ∂_ac P` over the columns `c` where `(a, c)` has sign `-s` and `∑ X_ac ∂_bc P`
over those where it has sign `s` are orthogonal for the Fischer inner product. For `s = 1` and
`a ≠ b` these are the two parts of `E a b P`. -/
theorem DiscreteSeries.inner_polarisation_eq_zero [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ} (hl : l.Injective)
    (h_prim : T.oscRows.IsCompactPrimitive l P) (h_harm : T.swap.IsLaplaceHarmonic P) (s : ℤˣ)
    {a b : R} (hab : ε a = ε b) :
    ⟪T.polarisation P b a (-s), T.polarisation P a b s⟫_ℂ = 0 := by
  -- The pairing in the claim is `N s a b`, which does not depend on `s`. The numbers `N 1 a b` are
  -- `≥ 0`, and their sum over the rows `b` with `ε b = ε a` is a pairing with the Laplacians of the
  -- columns, which is `0`. So all of them vanish.
  let u (a : R) (c d : C) : MvPolynomial ι ℂ :=
    _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) (_root_.MvPolynomial.pderiv (T.varEquiv (a, d)) P)
  let N (s : ℤˣ) (a b : R) : ℂ :=
    ∑ d with T.varSign (a, d) = -s, ∑ c with T.varSign (a, c) = s, ⟪u a c d, u b c d⟫_ℂ
  have u_comm (a : R) (c d : C) : u a c d = u a d c := pderiv_comm ..
  have N_neg (s : ℤˣ) (a b : R) : N (-s) a b = N s a b := by
    simp only [N, neg_neg]
    rw [sum_comm]
    simp only [u_comm a, u_comm b]
  -- `X` is adjoint to `pderiv`; no commutator term arises, as the two columns have opposite signs.
  have inner_pol (s : ℤˣ) {a b : R} (hab : ε a = ε b) :
      ⟪T.polarisation P b a (-s), T.polarisation P a b s⟫_ℂ = N s a b := by
    have sign_eq (c : C) : T.varSign (b, c) = T.varSign (a, c) := by simp only [pairSign, hab]
    simp only [polarisation, sum_inner, sign_eq, N]
    refine sum_congr rfl fun d hd ↦ (inner_sum ..).trans (sum_congr rfl fun c hc ↦ ?_)
    have hcd : T.varEquiv (a, c) ≠ T.varEquiv (b, d) := by
      grind [T.varEquiv.injective.eq_iff, neg_units_ne_self]
    rw [inner_X_mul.1, pderiv_mul, pderiv_X_of_ne hcd, zero_mul, zero_add, inner_X_mul.2,
      u_comm b]
  -- `N 1 a b` is a sum of squared norms for `a = b`, and one squared norm by
  -- `polarisation_one_eq_of_lt` otherwise.
  have N_nonneg (a b : R) (hb : b ∈ univ.filter (ε · = ε a)) : 0 ≤ N 1 a b := by
    have hab : ε a = ε b := (mem_filter.1 hb).2.symm
    obtain h_lt | h_eq | h_gt := lt_trichotomy (l b) (l a)
    · rw [← inner_pol 1 hab, polarisation_one_eq_of_lt h_prim hab h_lt]
      exact CStarModule.inner_self_nonneg
    · obtain rfl : b = a := hl h_eq
      exact sum_nonneg fun d _ ↦ sum_nonneg fun c _ ↦ CStarModule.inner_self_nonneg
    · rw [← N_neg, ← inner_pol (-1) hab, neg_neg, polarisation_one_eq_of_lt h_prim hab.symm h_gt]
      exact CStarModule.inner_self_nonneg
  -- Summing `u b c d` over the block of `a` gives a Laplacian of `P`, up to sign.
  have N_sum (a : R) : ∑ b with ε b = ε a, N 1 a b = 0 := by
    simp only [N]
    refine sum_comm.trans <| sum_eq_zero fun d hd ↦ sum_comm.trans <| sum_eq_zero fun c hc ↦ ?_
    have sign_c {b : R} (hb : ε b = ε a) : T.varSign (b, c) = 1 := by
      simpa only [pairSign, hb] using (mem_filter.1 hc).2
    have sign_d {b : R} (hb : ε b = ε a) : T.varSign (b, d) = -1 := by
      simpa only [pairSign, hb] using (mem_filter.1 hd).2
    have hcd : ε' c ≠ ε' d := by grind [pairSign, neg_units_ne_self]
    have block (b : R) : T.swap.varSign (c, b) = -1 ↔ ε b = ε a := by
      have sign_a : T.globalSign * ε' c * ε a = 1 := (mul_right_comm ..).trans (sign_c rfl)
      simp only [pairSign, neg_mul, neg_inj]
      rw [← sign_a, _root_.mul_right_inj]
    have laplacian : T.swap.fockLaplacian c d P = -∑ b with ε b = ε a, u b c d := by
      rw [fockLaplacian, LinearMap.sum_apply, filter_congr fun b _ ↦ block b, ← sum_neg_distrib]
      refine sum_congr rfl fun b hb ↦ ?_
      have swap_d : T.swap.varSign (d, b) = 1 := by
        simpa [mul_right_comm T.globalSign, neg_eq_iff_eq_neg, pairSign] using sign_d
          (mem_filter.1 hb).2
      simp [u, (block b).2 (mem_filter.1 hb).2, swap_d, glOp, raiseOp, lowerOp]
    rw [← inner_sum, neg_eq_zero.1 (laplacian.symm.trans (h_harm c d hcd)), inner_zero_right]
  have N_zero : N 1 a b = 0 :=
    (sum_eq_zero_iff_of_nonneg (N_nonneg a)).1 (N_sum a) b (mem_filter.2 ⟨mem_univ b, hab.symm⟩)
  rw [inner_pol s hab]
  obtain rfl | rfl := units_eq_one_or s <;> simp only [N_neg, N_zero]

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns. If the rows `a`, `b` have equal sign and
`s * l b < s * l a`, then the polarisation `∑ X_ac ∂_bc P` over the columns `c` where `(b, c)` has
sign `s` is zero. -/
theorem DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ} (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) {s : ℤˣ} {a b : R} (hab : ε a = ε b)
    (h_lt : s * l b < s * l a) :
    T.polarisation P a b s = 0 := by
  -- The two parts of a raising operator are equal on `P`, and they are orthogonal.
  have pol_eq : T.polarisation P b a (-s) = T.polarisation P a b s := by
    obtain rfl | rfl := units_eq_one_or s
    · exact (polarisation_one_eq_of_lt h_prim hab (by simpa using h_lt)).symm
    · exact polarisation_one_eq_of_lt h_prim hab.symm (by simpa using h_lt)
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  simpa only [pol_eq] using inner_polarisation_eq_zero hl h_prim h_harm s hab

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns, and let `E a a` act on it by the entry `Λ_a` of
the lowest `K`-type. Put `k = s * (Λ_a - v)`, where `v` is the weight of the vacuum in row `a`. If
`k ≥ 0`, then `P` has degree `k` in the variables of sign `s` of row `a`, and it does not depend on
the variables of sign `-s` of that row. -/
theorem DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive [DecidableEq R]
    [DecidableEq C] [Fintype ι] {P : MvPolynomial ι ℂ}
    (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) {s : ℤˣ} {a : R}
    (h_wt : T.oscRows.E a a P = (l.lowestKType a : ℂ) • P) (h_nonneg : 0 ≤ s * T.relWeight l a) :
    T.polarisation P a a s = ((s * T.relWeight l a : ℤ) : ℂ) • P ∧
      ∀ c : C, T.varSign (a, c) = -s → _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) P = 0 := by
  set k : ℤ := s * T.relWeight l a with hk
  have pol_diag : T.polarisation P a a s = T.polarisation P a a (-s) + (k : ℂ) • P := by
    have h_E : T.oscRows.E a a P = T.polarisation P a a 1 - T.polarisation P a a (-1) +
        (T.vacuumWeight (ε a) : ℂ) • P := by simp [oscRows_E_eq_polarisation_sub]
    obtain rfl | rfl := units_eq_one_or s <;> simp [hk, sub_smul, ← h_wt, h_E]
  -- Orthogonality reads `‖Q‖ ^ 2 + k * ⟪Q, P⟫ = 0` for `Q = polarisation P a a (-s)`, and `⟪Q, P⟫`
  -- is the sum of the squared norms of the derivatives in question.
  have inner_eq : ⟪T.polarisation P a a (-s), P⟫_ℂ = ∑ c with T.varSign (a, c) = -s,
      ⟪_root_.MvPolynomial.pderiv (T.varEquiv (a, c)) P, _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) P⟫_ℂ := by
    simp only [polarisation, sum_inner, inner_X_mul.1]
  have inner_nonneg : 0 ≤ (k : ℂ) * ⟪T.polarisation P a a (-s), P⟫_ℂ := by
    rw [inner_eq]
    exact mul_nonneg (mod_cast h_nonneg) (sum_nonneg fun c _ ↦ CStarModule.inner_self_nonneg)
  have orth : ⟪T.polarisation P a a (-s), T.polarisation P a a (-s)⟫_ℂ +
      (k : ℂ) * ⟪T.polarisation P a a (-s), P⟫_ℂ = 0 := by
    rw [← inner_smul_right, ← inner_add_right, ← pol_diag]
    exact inner_polarisation_eq_zero hl h_prim h_harm s rfl
  have pol_zero : T.polarisation P a a (-s) = 0 := inner_self_eq_zero.1
    ((add_eq_zero_iff_of_nonneg CStarModule.inner_self_nonneg inner_nonneg).1 orth).1
  refine ⟨by rw [pol_diag, pol_zero, zero_add], fun c hc ↦ ?_⟩
  rw [pol_zero, inner_zero_left] at inner_eq
  exact inner_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun c _ ↦ CStarModule.inner_self_nonneg).1 inner_eq.symm c
      (mem_filter.2 ⟨mem_univ c, hc⟩))

omit [Fintype R] in
/-- If each mixed derivative `∂_ac ∂_bc Φ` with `ε a ≠ ε b` vanishes, then the Laplacians of the
rows, which are sums of such derivatives up to sign, kill `Φ`. -/
theorem FockDualPair.IsTermwiseHarmonic.isLaplaceHarmonic {Φ : MvPolynomial ι ℂ}
    (hΦ : T.IsTermwiseHarmonic Φ) : T.IsLaplaceHarmonic Φ := by
  intro a b hab
  rw [fockLaplacian, LinearMap.sum_apply]
  refine sum_eq_zero fun c hc ↦ ?_
  have sign_a : T.varSign (a, c) = -1 := (mem_filter.1 hc).2
  have sign_b : T.varSign (b, c) = 1 := by
    simpa [pairSign, units_ne_iff_eq_neg.1 hab] using sign_a
  simp [glOp, raiseOp, lowerOp, sign_a, sign_b, hΦ a b c hab]

/-- Let `Φ ≠ 0` be termwise harmonic along rows and columns and `K`-highest for both actions, with
the lowest `K`-type of `l` as weight for the row action and any weight `ν` for the column action.
Then `Φ` is a pre-joint harmonic: nonzero, killed by the compact raising operators of the columns
and by the Laplacians of both sides, and highest of weight `l.lowestKType` for the rows. -/
lemma FockDualPair.IsJointHighest.isPreJointHarmonic [DecidableEq R] [DecidableEq C] [Fintype ι]
    {Φ : MvPolynomial ι ℂ} {ν : C → ℤ} (hΦ : T.IsJointHighest l l' Φ l.lowestKType ν) :
    T.IsPreJointHarmonic l l' Φ := by
  obtain ⟨-, raise_col⟩ := hΦ.isKHighest_cols
  exact ⟨hΦ.ne_zero, raise_col, hΦ.isTermwiseHarmonic.isLaplaceHarmonic, hΦ.isKHighest_rows,
    hΦ.isTermwiseHarmonic_swap.isLaplaceHarmonic⟩

/-- A combination `P - c • Q` of pre-joint harmonics (nonzero polynomials killed by the Laplacians
and the compact raising operators of both sides, of weight `l.lowestKType` for the rows) is again
one, unless it is zero. -/
theorem FockDualPair.IsPreJointHarmonic.sub_smul [DecidableEq R] [DecidableEq C] [Fintype ι]
    {P Q : MvPolynomial ι ℂ} {c : ℂ}
    (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) (h_ne : P ≠ c • Q) :
    T.IsPreJointHarmonic l l' (P - c • Q) := by
  obtain ⟨-, P_raise_col, P_harm_row, ⟨P_weight, P_raise_row⟩, P_harm_col⟩ := hP
  obtain ⟨-, Q_raise_col, Q_harm_row, ⟨Q_weight, Q_raise_row⟩, Q_harm_col⟩ := hQ
  refine ⟨sub_ne_zero.2 h_ne, fun a b hab h_lt ↦ ?_, fun a b hab ↦ ?_,
    ⟨fun a ↦ ?_, fun a b hab h_lt ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · simp [P_raise_col a b hab h_lt, Q_raise_col a b hab h_lt]
  · simp [P_harm_row a b hab, Q_harm_row a b hab]
  · simp [P_weight a, Q_weight a, smul_sub, smul_comm c]
  · simp [P_raise_row a b hab h_lt, Q_raise_row a b hab h_lt]
  · simp [P_harm_col a b hab, Q_harm_col a b hab]

/-! ### The value at the matrix of the matching -/

/-- The 0-1 matrix of the matching, as a point of `ι → ℂ`: the coordinate of the variable `(r, c)`
is `1` if row `r` is matched with column `c`, and `0` if not. -/
noncomputable def FockDualPair.matchingPoint (T : FockDualPair ε ε' ι) (l : HCParam ε)
    (l' : HCParam ε') (i : ι) : ℂ :=
  if T.IsMatchedPair l l' (T.varEquiv.symm i).1 (T.varEquiv.symm i).2 then 1 else 0

/-- The coordinate `(r, c)` of the 0-1 matrix of the matching is nonzero exactly when row `r` is
matched with column `c`. -/
theorem FockDualPair.matchingPoint_ne_zero_iff (r : R) (c : C) :
    T.matchingPoint l l' (T.varEquiv (r, c)) ≠ 0 ↔ T.IsMatchedPair l l' r c := by
  rw [matchingPoint, Equiv.symm_apply_apply, ite_ne_right_iff, and_iff_left one_ne_zero]

/-- The variable `i` is an eigendirection of `F` at the point `x` if `F` is an eigenvector of a
linear vector field `∑ k ∈ S, X (a k) * ∂ (b k)` of which exactly one term, a multiple of `∂ i`,
is nonzero at `x`. -/
inductive DiscreteSeries.IsEigenDirection (F : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : Prop
  /-- The vector field has the terms `X (a k) * ∂ (b k)` for `k ∈ S` and the eigenvalue `μ` on
  `F`. Its term of index `j` differentiates in `i`, and `X (a k)` is nonzero at `x` only for
  `k = j`. -/
  | intro (κ : Type) (S : Finset κ) (a b : κ → ι) (j : κ) (μ : ℂ)
      (mem : j ∈ S) (direction_eq : b j = i) (ne_zero_iff : ∀ k : κ, x (a k) ≠ 0 ↔ k = j)
      (eigen : ∑ k ∈ S, X (a k) * _root_.MvPolynomial.pderiv (b k) F = μ • F) : DiscreteSeries.IsEigenDirection F x i

/-- The translation `G ↦ G (X + x)` commutes with partial derivatives. -/
theorem DiscreteSeries.bind₁_X_add_C_pderiv {τ : Type*} (x : τ → ℂ) (G : MvPolynomial τ ℂ) (i : τ) :
    bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) (_root_.MvPolynomial.pderiv i G) =
      _root_.MvPolynomial.pderiv i (bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) G) := by
  induction G using induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    obtain rfl | h_ne := eq_or_ne n i <;> simp [*]

/-- The constant coefficient of `G (X + x)` is the value of `G` at `x`. -/
theorem DiscreteSeries.coeff_zero_bind₁_X_add_C {τ : Type*} (x : τ → ℂ) (G : MvPolynomial τ ℂ) :
    (bind₁ (fun j : τ ↦ X j + MvPolynomial.C (x j)) G).coeff 0 = eval x G := by
  rw [← constantCoeff_eq]
  induction G using induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp [hp]

/-- A nonzero polynomial `F` that vanishes at `x` depends on a variable `i` that is not an
eigendirection at `x`: `F` is an eigenvector of no linear vector field `∑ k, X (a k) * ∂ (b k)`
whose only nonzero term at `x` is a multiple of `∂ i`. -/
theorem DiscreteSeries.exists_not_isEigenDirection {F : MvPolynomial ι ℂ} {x : ι → ℂ}
    (hF : F ≠ 0) (hx : eval x F = 0) :
    ∃ i : ι, _root_.MvPolynomial.pderiv i F ≠ 0 ∧ ¬IsEigenDirection F x i := by
  classical
  -- Take a monomial of least degree in the Taylor series `H = F (X + x)`. It is not constant, so
  -- its exponent is `t + single i 1` for some variable `i`. Compare the coefficients of `t`.
  let shift (y : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    bind₁ fun i ↦ X i + MvPolynomial.C (y i)
  have shift_pderiv (G : MvPolynomial ι ℂ) (i : ι) : shift x (_root_.MvPolynomial.pderiv i G) = _root_.MvPolynomial.pderiv i (shift x G) :=
    bind₁_X_add_C_pderiv x G i
  set H : MvPolynomial ι ℂ := shift x F with hH
  have shift_back : shift (-x) H = F := by simp [hH, shift, bind₁_bind₁]
  have H_ne : H ≠ 0 := fun h_zero ↦ hF (by rw [← shift_back, h_zero, map_zero])
  obtain ⟨n, n_mem, n_min⟩ := H.support.exists_min_image Finsupp.degree (support_nonempty.2 H_ne)
  have n_ne : n ≠ 0 := by
    rintro rfl
    exact mem_support_iff.1 n_mem ((coeff_zero_bind₁_X_add_C x F).trans hx)
  obtain ⟨i, hi⟩ : ∃ i : ι, n i ≠ 0 := Finsupp.ne_iff.1 n_ne
  obtain ⟨t, rfl⟩ : ∃ t : ι →₀ ℕ, n = t + Finsupp.single i 1 :=
    le_iff_exists_add'.1 (Finsupp.single_le_iff.2 hi.pos)
  have coeff_low (m : ι →₀ ℕ) (h_le : m.degree ≤ t.degree) : H.coeff m = 0 := by
    by_contra h_ne
    grind [n_min m (mem_support_iff.2 h_ne), Finsupp.degree_single]
  have coeff_pderiv_ne : (_root_.MvPolynomial.pderiv i H).coeff t ≠ 0 := by
    simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using mem_support_iff.1 n_mem
  refine ⟨i, fun h_zero ↦ coeff_pderiv_ne (by simp [hH, ← shift_pderiv, h_zero]), ?_⟩
  rintro ⟨κ, S, a, b, j, μ, hj, rfl, only_j, eigen⟩
  -- The operators `X u * ∂ v` keep the degree, so they do not contribute to the coefficient of `t`.
  have coeff_X_mul_pderiv (u v : ι) : (X u * _root_.MvPolynomial.pderiv v H).coeff t = 0 := by
    rw [coeff_X_mul']
    refine ite_eq_right_iff.2 fun hu ↦ ?_
    have h_deg : (t - Finsupp.single u 1 + Finsupp.single v 1).degree = t.degree := by
      conv_rhs => rw [← t.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hu)]
      simp only [map_add, Finsupp.degree_single]
    rw [coeff_pderiv, coeff_low _ h_deg.le, zero_mul]
  refine mul_ne_zero ((only_j j).2 rfl) coeff_pderiv_ne ?_
  calc x (a j) * (_root_.MvPolynomial.pderiv (b j) H).coeff t
      = ∑ k ∈ S, x (a k) * (_root_.MvPolynomial.pderiv (b k) H).coeff t := by
        symm
        refine sum_eq_single_of_mem j hj fun k _ hk ↦ ?_
        rw [of_not_not (mt (only_j k).1 hk), zero_mul]
    _ = (shift x (∑ k ∈ S, X (a k) * _root_.MvPolynomial.pderiv (b k) F)).coeff t := by
        simp only [map_sum, map_mul, shift_pderiv, ← hH, coeff_sum]
        simp [shift, add_mul, coeff_X_mul_pderiv]
    _ = 0 := by simp [eigen, ← hH, coeff_low t le_rfl]

/-- Let `l`, `l'` match and let `s` be the sign of the variable `(r, c)`. Call an integer large if
it exceeds `card C - card R`, and let `ξ = l r - 2γ + card C`, with `γ = T.rowShift` the constant of
the row action, be the centred parameter of row `r`. Either `-s * ξ` is large, or one of three pairs
is matched: `(r, c)` itself, with `s * ξ` large; a pair `(r, d)` with `ε' d = ε' c` and
`s * l' d < s * l' c`; or a pair `(a, c)` with `ε a = ε r` and `s * l r < s * l a`. -/
theorem IsMatch.lt_or_exists_isMatchedPair (hm : IsMatch T l l') (r : R) (c : C) {s : ℤˣ}
    (hs : T.varSign (r, c) = s) :
    card C - card R < -(s : ℤ) * T.centredParam l r ∨
      (card C - card R < (s : ℤ) * T.centredParam l r ∧ T.IsMatchedPair l l' r c) ∨
      (∃ d : C, ε' d = ε' c ∧ s * l' d < s * l' c ∧ T.IsMatchedPair l l' r d) ∨
      ∃ a : R, ε a = ε r ∧ s * l r < s * l a ∧ T.IsMatchedPair l l' a c := by
  refine or_iff_not_imp_left.2 fun h_small ↦ ?_
  -- Row `r` is matched with a column `d`, and the variable `(r, d)` has the sign `s`.
  have r_not_free : ¬|T.centredParam l r| < card R - card C := by grind [Units.val_neg]
  obtain ⟨d, hrd⟩ : ∃ d : C, T.IsMatchedPair l l' r d := (hm.left r).resolve_right r_not_free
  have sign_rd : T.varSign (r, d) = s := by grind [Units.val_neg, Units.ext_iff]
  have block_d : ε' d = ε' c := mul_left_cancel (sign_rd.trans hs.symm)
  have r_large : |(card R - card C : ℤ)| < s * T.centredParam l r := by
    simpa only [sign_rd] using hrd.2
  obtain h_lt | h_eq | h_gt := lt_trichotomy (s * l' d) (s * l' c)
  · exact .inr (.inl ⟨d, block_d, h_lt, hrd⟩)
  · obtain rfl : d = c := hm.hasGap_column.injective (mul_left_cancel₀ s.ne_zero h_eq)
    exact .inl ⟨((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans_lt r_large, hrd⟩
  · -- The parameter of column `c` is further out than that of `d`, so `c` is matched too.
    have param_rd : T.centredParam l r = -T.swap.centredParam l' d := hrd.1
    have c_not_free : ¬|T.swap.centredParam l' c| < card C - card R := by grind
    obtain ⟨a, hac⟩ : ∃ a : R, T.IsMatchedPair l l' a c := (hm.right c).resolve_right c_not_free
    have a_above : s * l r < s * l a := by grind
    have sign_ac : T.varSign (a, c) = s := by grind [Units.ext_iff]
    have block_a : ε a = ε r := mul_left_cancel (mul_right_cancel (sign_ac.trans hs.symm))
    exact .inr (.inr ⟨a, block_a, a_above, hac⟩)

/-- Let `l`, `l'` match and let row `a` be matched with column `c`. If `F` is an eigenvector of the
polarisation `∑ X_ad ∂_rd` from row `r` to row `a`, summed over the columns `d` where `(r, d)` has
the sign of `(r, c)`, then `(r, c)` is an eigendirection of `F` at the 0-1 matrix of the
matching. -/
theorem IsMatch.isEigenDirection_of_polarisation (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    {a r : R} {c : C} {μ : ℂ} (hac : T.IsMatchedPair l l' a c)
    (h_eigen : T.polarisation F a r (T.varSign (r, c)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by
  have only_c (d : C) : T.matchingPoint l l' (T.varEquiv (a, d)) ≠ 0 ↔ d = c := by
    grind [matchingPoint_ne_zero_iff, hm.col_eq_of_isMatchedPair]
  have field : ∑ d with T.varSign (r, d) = T.varSign (r, c),
      X (T.varEquiv (a, d)) * _root_.MvPolynomial.pderiv (T.varEquiv (r, d)) F = μ • F := h_eigen
  exact ⟨C, _, fun d ↦ T.varEquiv (a, d), fun d ↦ T.varEquiv (r, d), c, μ, by simp, rfl, only_c,
    field⟩

/-- Let `l`, `l'` match and let row `r` be matched with column `d`. If `F` is an eigenvector of the
polarisation from column `c` to column `d` over the variables with the sign of `(r, c)`, then
`(r, c)` is an eigendirection of `F` at the 0-1 matrix of the matching. -/
theorem IsMatch.isEigenDirection_of_swap_polarisation (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    {r : R} {c d : C} {μ : ℂ} (hrd : T.IsMatchedPair l l' r d)
    (h_eigen : T.swap.polarisation F d c (T.swap.varSign (c, r)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by
  have only_r (a : R) : T.matchingPoint l l' (T.varEquiv (a, d)) ≠ 0 ↔ a = r := by
    grind [matchingPoint_ne_zero_iff, hm.row_eq_of_isMatchedPair]
  have field : ∑ a with T.swap.varSign (c, a) = T.swap.varSign (c, r),
      X (T.varEquiv (a, d)) * _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) F = μ • F := h_eigen
  exact ⟨R, _, fun a ↦ T.varEquiv (a, d), fun a ↦ T.varEquiv (a, c), r, μ, by simp, rfl, only_r,
    field⟩

variable [DecidableEq R] [DecidableEq C] [Fintype ι]

/-- Let `l`, `l'` match. A pre-joint harmonic `F` (nonzero, killed by the Laplacians and the compact
raising operators of both sides, of weight `l.lowestKType` for the rows) does not vanish at the
point `T.matchingPoint l l'`, the 0-1 matrix of the matching. -/
theorem IsMatch.eval_matchingPoint_ne_zero (hm : IsMatch T l l') {F : MvPolynomial ι ℂ}
    (hF : T.IsPreJointHarmonic l l' F) :
    eval (T.matchingPoint l l') F ≠ 0 := by
  -- Otherwise `F` depends on a variable `(r, c)` that is not an eigendirection at the point. In
  -- each case of `lt_or_exists_isMatchedPair` a polarisation contradicts this.
  intro value_zero
  obtain ⟨F_ne, raise_col, harm_row, ⟨weight, raise_row⟩, harm_col⟩ := hF
  replace harm_row : T.swap.swap.IsLaplaceHarmonic F := by rwa [swap_swap]
  obtain ⟨i, pderiv_ne, not_eigen⟩ := exists_not_isEigenDirection F_ne value_zero
  obtain ⟨⟨r, c⟩, rfl⟩ := T.varEquiv.surjective i
  let s : ℤˣ := T.varSign (r, c)
  -- If `u` times the centred parameter of row `r` exceeds `card C - card R`, then of the variables
  -- of row `r`, `F` contains only those of sign `u`, and it is an eigenvector of Euler's field on
  -- them.
  have pure (u : ℤˣ) (hu : card C - card R < (u : ℤ) * T.centredParam l r) :
      T.polarisation F r r u = ((u * T.relWeight l r : ℤ) : ℂ) • F ∧
        ∀ d : C, T.varSign (r, d) = -u → _root_.MvPolynomial.pderiv (T.varEquiv (r, d)) F = 0 :=
    polarisation_self_eq_smul_of_isCompactPrimitive hm.hasGap_row.injective raise_row harm_col
      (weight r)
      (hm.sign_mul_relWeight_nonneg r u hu)
  obtain h_large | ⟨h_large, hrc⟩ | ⟨d, block_d, h_lt, hrd⟩ | ⟨a, block_a, h_lt, hac⟩ :=
    hm.lt_or_exists_isMatchedPair r c (s := s) rfl
  · exact pderiv_ne ((pure (-s) h_large).2 c (neg_neg s).symm)
  · exact not_eigen (hm.isEigenDirection_of_polarisation hrc (pure s h_large).1)
  · -- The part of sign `s` of a raising operator of the columns kills `F`.
    have kill : T.swap.polarisation F d c (T.swap.varSign (c, r)) = (0 : ℂ) • F := by
      rw [zero_smul, show T.swap.varSign (c, r) = -s by
        simp [s, mul_right_comm T.globalSign, pairSign]]
      exact polarisation_eq_zero_of_isCompactPrimitive hm.hasGap_column.injective raise_col harm_row
        block_d
        (by simpa using h_lt)
    exact not_eigen (hm.isEigenDirection_of_swap_polarisation hrd kill)
  · -- So does the part of sign `s` of a raising operator of the rows.
    have kill : T.polarisation F a r s = (0 : ℂ) • F := by
      rw [zero_smul]
      exact polarisation_eq_zero_of_isCompactPrimitive hm.hasGap_row.injective raise_row harm_col
        block_a
        h_lt
    exact not_eigen (hm.isEigenDirection_of_polarisation hac kill)

/-- Uniqueness of the joint harmonic up to a scalar. If the parameters `l` of the rows and `l'` of
the columns match, then any two pre-joint harmonics of `T` (nonzero polynomials killed by the
Laplacians and the compact raising operators of both sides, of weight `l.lowestKType` for the rows)
are proportional.

This proves the case of the multiplicity one part of Howe's (GL, GL)-duality that is used. -/
theorem IsMatch.unique (hm : IsMatch T l l') {P Q : MvPolynomial ι ℂ}
    (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) :
    ∃ c : ℂ, P = c • Q := by
  -- Let `x` be the 0-1 matrix of the matching. The polynomial `P - (P x / Q x) • Q` vanishes at
  -- `x`. If it were not zero, it would be a pre-joint harmonic, and these do not vanish at `x`.
  let x : ι → ℂ := T.matchingPoint l l'
  let c : ℂ := eval x P / eval x Q
  have value_zero : eval x (P - c • Q) = 0 := by
    rw [map_sub, smul_eval, div_mul_cancel₀ _ (hm.eval_matchingPoint_ne_zero hQ), sub_self]
  exact ⟨c, by_contra fun h_ne ↦ hm.eval_matchingPoint_ne_zero (hP.sub_smul hQ h_ne) value_zero⟩

/-- Let `Φ` be a joint harmonic for `T`, `l`, `l'`: a nonzero polynomial, with `l` and `l'`
matching, that is `K`-highest for the row and column actions with the weights of the two lowest
`K`-types, and termwise harmonic for `T` and `T.swap`. Termwise harmonic means no monomial contains
two variables of one column from rows of opposite signs, or two variables of one row from columns of
opposite signs. Then every polynomial `P` that is termwise harmonic in both ways, is `K`-highest of
weight `l.lowestKType` for the row action `T.oscRows`, and is killed by the compact raising
operators for `l'` of the column action `T.swap.oscRows` is a scalar multiple `c • Φ`. -/
theorem IsJointHarmonic.exists_eq_smul_of_row_weight {Φ P : MvPolynomial ι ℂ}
    (hΦ : IsJointHarmonic T l l' Φ) (h_harmonic : T.IsTermwiseHarmonic P)
    (h_harmonic_swap : T.swap.IsTermwiseHarmonic P)
    (h_rows : l.IsKHighest T.oscRows l.lowestKType P)
    (h_cols : T.swap.oscRows.IsCompactPrimitive l' P) :
    ∃ c : ℂ, P = c • Φ := by
  obtain rfl | h_ne := eq_or_ne P 0
  · exact ⟨0, (zero_smul ℂ Φ).symm⟩
  · have hP : T.IsPreJointHarmonic l l' P := ⟨h_ne, h_cols, h_harmonic.isLaplaceHarmonic, h_rows,
      h_harmonic_swap.isLaplaceHarmonic⟩
    exact hΦ.unique hP hΦ.isJointHighest.isPreJointHarmonic

end New

end JointHarmonicUnique

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_placeOfEmb _root_.GRHReadable.New.natCast_mem_placeOfEmb _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `g(0) = 0`, then `(exp g)' = exp g * g'`, where `exp g` is `expSubst g`. -/
lemma derivative_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    d⁄dX ℂ_[p] (expSubst g) = expSubst g * d⁄dX ℂ_[p] g := by
  rw [expSubst, derivative_subst (.of_constantCoeff_zero' hg_zero), derivative_exp]

/-- If `g(0) = 0`, then `s g(X) - g(δ X)` has constant term `0`. -/
lemma constantCoeff_smul_sub_rescale {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (s δ : ℂ_[p]) : constantCoeff (s • g - rescale δ g) = 0 := by
  simp [constantCoeff_rescale, hg_zero]

section Bounds

/-- Let `g` be a series in any variables and `r ≥ 0`. If the coefficients of `g` in degrees `≤ l`
have norm at most `r`, those of `g ^ j` in these degrees have norm at most `r ^ j`. -/
lemma norm_coeff_pow_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (j : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(g ^ j).coeff m‖ ≤ r ^ j := by
  classical
  induction j generalizing m with
  | zero => by_cases hm_zero : m = 0 <;> simp [MvPowerSeries.coeff_one, hm_zero]
  | succ j ih =>
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
    have h_deg : x.1.degree + x.2.degree ≤ l := by
      rwa [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    grw [norm_mul, ih (m := x.1) (by omega), hg x.2 (by omega)]

/-- Let `g` be a series in any variables with `g(0) = 0`, with coefficients in degrees `≤ l` of
norm at most `r`, where `r ≥ 0`, and let `f = ∑ f_j X ^ j` satisfy `‖f_j‖ r ^ j ≤ s` for all `j`.
Then the coefficients of `f(g)` in degrees `≤ l` have norm at most `s`. -/
lemma norm_coeff_subst_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r s : ℝ}
    {f : ℂ_[p]⟦X⟧} (hg_zero : g.constantCoeff = 0) (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(f.subst g).coeff m‖ ≤ s := by
  have hs : 0 ≤ s := le_trans (by positivity) (hf 0)
  rw [coeff_subst (.of_constantCoeff_zero hg_zero)]
  -- The norm is ultrametric, so it suffices to bound each term `f_j (g ^ j)_m`.
  refine finsum_induction (‖·‖ ≤ s) (by rwa [norm_zero])
    (fun x y hx hy ↦ (norm_add_le_max x y).trans (max_le hx hy)) fun j ↦ ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff j f‖ * ‖(g ^ j).coeff m‖ ≤ ‖coeff j f‖ * r ^ j := by
        grw [norm_coeff_pow_le hr hg j hm]
    _ ≤ s := hf j

end Bounds

/-- If the coefficients of the series `g` in one variable below the degree `l` have norm at most
`r`, where `r ≥ 0`, those of `g ^ j` below the degree `l` have norm at most `r ^ j`. -/
lemma norm_coeff_pow_le_of_lt {g : ℂ_[p]⟦X⟧} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ n < l, ‖coeff n g‖ ≤ r) (j : ℕ) {n : ℕ} (hn : n < l) : ‖coeff n (g ^ j)‖ ≤ r ^ j := by
  refine norm_coeff_pow_le (l := n) hr (fun m hm ↦ ?_) j (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

/-- Let `g` be a series in one variable with `g(0) = 0`, with coefficients below the degree `l`
of norm at most `r`, where `r ≥ 0`, and let `f = ∑ f_j X ^ j` satisfy `‖f_j‖ r ^ j ≤ s` for all
`j`. Then the coefficients of `f(g)` below the degree `l` have norm at most `s`. -/
lemma norm_coeff_subst_le_of_lt {f g : ℂ_[p]⟦X⟧} {l : ℕ} {r s : ℝ}
    (hg_zero : constantCoeff g = 0) (hr : 0 ≤ r) (hg : ∀ n < l, ‖coeff n g‖ ≤ r)
    (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s) {n : ℕ} (hn : n < l) : ‖coeff n (f.subst g)‖ ≤ s := by
  refine norm_coeff_subst_le (l := n) hg_zero hr (fun m hm ↦ ?_) hf (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

/-- A triangular system: let `x = X ^ 2 + ⋯` be integral below the degree `l` and `R` a polynomial.
If the coefficients of `R(x)` below the degree `l` have norm at most `s`, then so do the
coefficients `R_i` of `R` with `2 i < l`. -/
lemma norm_coeff_le_of_aeval {x : ℂ_[p]⟦X⟧} {l : ℕ} {s : ℝ} (h_dvd : X ^ 2 ∣ x)
    (h_two : coeff 2 x = 1) (hx : ∀ n < l, ‖coeff n x‖ ≤ 1) {R : Polynomial ℂ_[p]}
    (hR : ∀ n < l, ‖coeff n (R.aeval x)‖ ≤ s) {i : ℕ} (hi : 2 * i < l) : ‖R.coeff i‖ ≤ s := by
  -- Induction on `i`: in degree `2 i` only the powers `x ^ j` with `j ≤ i` contribute to `R(x)`,
  -- and `x ^ i` has the coefficient `1` there.
  obtain ⟨u, rfl⟩ := h_dvd
  have hu : constantCoeff u = 1 := by simpa [coeff_X_pow_mul'] using h_two
  have hs : HasSubst (X ^ 2 * u) := .of_constantCoeff_zero' (by simp)
  have h_pow (j n : ℕ) :
      coeff n ((X ^ 2 * u) ^ j) = if 2 * j ≤ n then coeff (n - 2 * j) (u ^ j) else 0 := by
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  have h_lead : coeff (2 * i) ((X ^ 2 * u) ^ i) = 1 := by simp [h_pow i, hu]
  have h_zero (j : ℕ) (hj : i < j) : coeff (2 * i) ((X ^ 2 * u) ^ j) = 0 := by
    rw [h_pow, ite_eq_right (by omega)]
  have h_sum : coeff (2 * i) (R.aeval (X ^ 2 * u)) =
      ∑ j ∈ Finset.range i, R.coeff j * coeff (2 * i) ((X ^ 2 * u) ^ j) + R.coeff i := by
    rw [← subst_coe hs, coeff_subst' hs,
      finsum_eq_sum_of_support_subset (s := Finset.range (i + 1)) _ fun j hj ↦ ?_,
      Finset.sum_range_succ, h_lead]
    · simp
    · by_contra h_not
      exact hj (by simp [h_zero j (by simpa using h_not)])
  have h_lower : ‖∑ j ∈ Finset.range i, R.coeff j * coeff (2 * i) ((X ^ 2 * u) ^ j)‖ ≤ s := by
    refine norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hR _ hi)) fun j hj ↦ ?_
    have hj_lt : j < i := Finset.mem_range.1 hj
    have h_int : ‖coeff (2 * i) ((X ^ 2 * u) ^ j)‖ ≤ 1 :=
      (norm_coeff_pow_le_of_lt zero_le_one hx j hi).trans_eq (one_pow j)
    grw [norm_mul, h_int, mul_one, ih j hj_lt (by omega)]
  rw [eq_sub_of_add_eq' h_sum.symm, sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (hR _ hi) (by rwa [norm_neg]))

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, then `c ^ j / (j + 1)!` is
integral, as `v((j + 1)!) ≤ j / (p - 1)`. -/
lemma norm_pow_le_norm_factorial_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1).factorial : ℂ_[p])‖ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h_val : (p - 1) * padicValNat p (j + 1).factorial ≤ j :=
    Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero)
  have h_real : (padicValNat p (j + 1).factorial : ℝ) ≤ j / (p - 1) := by
    rw [le_div_iff₀' (sub_pos.2 hp), ← Nat.cast_pred (Fact.out : p.Prime).pos]
    exact_mod_cast h_val
  calc ‖c‖ ^ j ≤ (p : ℝ) ^ (-(j / (p - 1)) : ℝ) := by
        grw [hc, ← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    _ ≤ (p : ℝ) ^ (-(padicValNat p (j + 1).factorial : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg h_real)
    _ = ‖((j + 1).factorial : ℂ_[p])‖ := by
      simp [norm_natCast_eq_inv_pow_padicValNat (j + 1).factorial_ne_zero, Real.rpow_neg]

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, then `c ^ j / (j + 1)` is
integral. -/
lemma norm_pow_le_norm_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1 : ℕ) : ℂ_[p])‖ := by
  grw [norm_pow_le_norm_factorial_succ hc j, Nat.factorial_succ, Nat.cast_mul, norm_mul,
    norm_natCast_le_one ℂ_[p] j.factorial, mul_one]

/-- Let `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `c` divides
the coefficients of `g` below the degree `l`, that is, they have norm at most `‖c‖`, then it also
divides those of `exp g - 1`, where `exp g` is `expSubst g`. -/
lemma norm_coeff_expSubst_sub_one_le {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) {l : ℕ} (hg : ∀ n < l, ‖coeff n g‖ ≤ ‖c‖)
    {n : ℕ} (hn : n < l) : ‖coeff n (expSubst g - 1)‖ ≤ ‖c‖ := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg_zero
  have h_subst : expSubst g - 1 = (exp ℂ_[p] - 1).subst g := by
    rw [subst_sub hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom]
  rw [h_subst]
  refine norm_coeff_subst_le_of_lt hg_zero (norm_nonneg c) hg ?_ hn
  rintro (_ | j)
  · simp
  calc ‖coeff (j + 1) (exp ℂ_[p] - 1)‖ * ‖c‖ ^ (j + 1)
      = ‖c‖ ^ j / ‖((j + 1).factorial : ℂ_[p])‖ * ‖c‖ := by
        simp [coeff_one, coeff_exp, pow_succ, div_eq_inv_mul, mul_assoc]
    _ ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg c)
      (div_le_one_of_le₀ (norm_pow_le_norm_factorial_succ hc j) (norm_nonneg _))

/-- If `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, the series `log (1 + c X) / c`
is integral: it lies in the range of `seriesToCp`, the inclusion of the integral series. -/
lemma inv_smul_rescale_log_mem {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) :
    c⁻¹ • rescale c (log ℂ_[p]) ∈ seriesToCp.range := by
  rw [mem_range_seriesToCp]
  rintro (_ | j)
  · simp
  calc ‖coeff (j + 1) (c⁻¹ • rescale c (log ℂ_[p]))‖
      = ‖c‖⁻¹ * ‖c‖ * (‖c‖ ^ j / ‖((j + 1 : ℕ) : ℂ_[p])‖) := by
        simp [coeff_rescale, coeff_log, pow_succ, div_eq_mul_inv, mul_assoc, mul_left_comm]
    _ ≤ ‖c‖ ^ j / ‖((j + 1 : ℕ) : ℂ_[p])‖ :=
        mul_le_of_le_one_left (by positivity) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg c))
    _ ≤ 1 := div_le_one_of_le₀ (norm_pow_le_norm_succ hc j) (norm_nonneg _)

/-- For `m` prime to `p` the series `1 + X` has an `m`-th root with constant term `1` and integral
coefficients (it lies in the range of `seriesToCp`): the binomial series with exponent `1 / m`, as
its coefficients lie in `ℤ_p`. -/
lemma exists_pow_eq_one_add_X {m : ℕ} (hm : p.Coprime m) :
    ∃ b : ℂ_[p]⟦X⟧, b ∈ seriesToCp.range ∧ constantCoeff b = 1 ∧ b ^ m = 1 + X := by
  -- The exponent `r = 1 / m` lies in `ℤ_p`.
  obtain ⟨r, hr⟩ : ∃ r : ℤ_[p], m * r = 1 :=
    (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hm)).exists_right_inv
  let φ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have h_pow (k : ℕ) : binomialSeries ℤ_[p] r ^ k = binomialSeries ℤ_[p] (k * r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_one_mul, binomialSeries_add]
  have h_norm (x : ℤ_[p]) : ‖φ x‖ ≤ 1 :=
    (norm_algebraMap' ℂ_[p] (x : ℚ_[p])).trans_le x.norm_le_one
  refine ⟨(binomialSeries ℤ_[p] r).map φ, mem_range_seriesToCp.2 fun n ↦ h_norm _, ?_, ?_⟩
  · simp [← coeff_zero_eq_constantCoeff_apply]
  · simpa [← map_pow, h_pow, hr] using congrArg (map φ) (binomialSeries_nat (A := ℤ_[p]) 1)

/-- Two series with constant term `1` and the same `m`-th power, `m ≠ 0`, are equal. -/
lemma eq_of_pow_eq_pow_of_constantCoeff_eq_one {f g : ℂ_[p]⟦X⟧} {m : ℕ} (hm : m ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h_pow : f ^ m = g ^ m) : f = g := by
  set S : ℂ_[p]⟦X⟧ := ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i) with hS
  have h_geom : S * (f - g) = 0 := by rw [hS, (Commute.all f g).geom_sum₂_mul, h_pow, sub_self]
  have h_const : constantCoeff S = m := by simp [hS, hf, hg]
  have h_sum_ne : S ≠ 0 := fun h ↦ hm (by simpa [h, eq_comm] using h_const)
  simpa [h_sum_ne, sub_eq_zero] using h_geom

end New

end SeriesBounds
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassAinfWittCFlat _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

/-- A coefficient ring O is compact, being finite over the compact ring ℤ_ℓ. -/
instance instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions : CompactSpace O := compactSpace ℤ_[ℓ] O

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.SchwartzBruhat
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schwartz–Bruhat functions on a set of places and the Schrödinger model there

Functions on finite adelic vectors that only see the components at a set `S` of finite places, and
the action of the Heisenberg group on them when `S` is disjoint from its conjugate.

* `New.IsSchwartzBruhat S Ψ`: `Ψ` is Schwartz–Bruhat above `S`. Examples are the indicator
  `New.boxIndicator` of the vectors integral on `S` and the coset functions `New.cosetIndicator`.
* `New.IsSchwartzBruhat.eq_sum_cosetIndicator`, `New.IsSchwartzBruhat.mem_of_cosets`: such a
  function is a finite linear combination of coset functions.
* `New.schrodingerAct`: the Schrödinger model, with the Heisenberg law
  `New.schrodingerAct_schrodingerAct`. `New.semichar_smul_schrodingerAct` gives its form in the
  normalisation that represents the lattice, and its vacuum is the box function
  (`New.schrodingerAct_boxIndicator`).
* `New.Space.mem_range_schrodingerCombination`: every Schwartz–Bruhat function above `S` is a finite
  combination of Heisenberg translates of the box function.

Notions from other files:
* `New.idem S`: the finite adele with component 1 at the places of `S` and 0 elsewhere, so that
  `idem S • x` is the part of `x` at `S`.
* `New.stdLattice.selfDualAddChar`: a character of the finite adeles for which `Ô^n` is its own dual
  under the pairing `selfDualAddChar E (y* x)`.
* `Set.conjClosure`: the set `S ∪ S̄` of the places in `S` and their complex conjugates;
  `Set.IsConjDisjoint S` says that `S` and `S̄` are disjoint.
* `New.stdLattice.half` is `1 / 2`, `New.stdLattice.traceOneAdele` an integer `c₀` with
  `c₀ + c̄₀ = 1`, and `New.stdLattice.semichar x` is `selfDualAddChar E (c₀ / 2 * x* x)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.QuotientAddGroup _root_.OpenAddSubgroup _root_.Quotient _root_.QuotientAddGroup.Quotient _root_.GRHReadable.New.stdLattice _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Prod

attribute [local grind] IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E)) (g : Gf E n) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

/-! ### The Schrödinger model -/

variable {S}

namespace IsSchwartzBruhat

section

omit [DecidableEq n]

/-- The composite of a Schwartz–Bruhat function above `S` with an invertible matrix over the finite
adeles is Schwartz–Bruhat above `S`. -/
instance comp_mulVec (g : GL n (𝔸f E)) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (g.val *ᵥ x) := by
  simpa using comp g.inv (by simp) 0

/-- Let Ψ be Schwartz–Bruhat above S (instance `hΨ`) and t a finite idele, with Ψ(y) = Ψ(x) when
Ψ(x) ≠ 0 and t⁻¹(y − x) is integral on S. Then there is a finite set A of vectors q with Ψ(q) ≠ 0
such that Ψ = ∑_{q ∈ A} Ψ(q) · `cosetIndicator S t q`. -/
lemma eq_sum_cosetIndicator (t : (𝔸f E)ˣ)
    (h_per : ∀ x : n → 𝔸f E, Ψ x ≠ 0 → ∀ y : n → 𝔸f E,
      t⁻¹.val • (y - x) ∈ integralBox n S → Ψ y = Ψ x) :
    ∃ A : Finset (n → 𝔸f E), (∀ q ∈ A, Ψ q ≠ 0) ∧ Ψ = ∑ q ∈ A, Ψ q • cosetIndicator S t q := by
  classical
  -- Take one representative of each class modulo the open subgroup `U` and keep those at which
  -- `Ψ` does not vanish.
  let U : OpenAddSubgroup (n → 𝔸f E) :=
    comap (smulAddHom _ _ t⁻¹.val) (continuous_const_smul _) ⟨integralBox n S, isOpen_integralBox⟩
  have mem_box_iff {x y : n → 𝔸f E} :
      t⁻¹.val • (y - x) ∈ integralBox n S ↔ (y : _ ⧸ U.toAddSubgroup) = x :=
    (eq_iff_sub_mem (N := U.toAddSubgroup)).symm
  obtain ⟨C, hC, h_supp⟩ := hΨ.compact_support
  -- These classes are finitely many: each meets the compact set `C`, as `x` and `idem S • x`
  -- are congruent modulo `U`, and the quotient is discrete.
  have h_fin : (Function.support fun q : _ ⧸ U.toAddSubgroup ↦ Ψ q.out).Finite := by
    refine (hC.image continuous_mk).finite_of_discrete.subset fun q hq ↦ ⟨_, h_supp _ hq, ?_⟩
    -- `out q` and its part at `S` are congruent modulo `U`.
    have h_mem : t⁻¹.val • (idem S • q.out - q.out) ∈ integralBox n S := by
      simp +contextual [mem_integralBox, idem_mul_mem_Ô]
    exact (mem_box_iff.mp h_mem).trans q.out_eq
  refine ⟨h_fin.toFinset.image out, by simp, ?_⟩
  -- At `x` only the class of `x` contributes, so it suffices that `Ψ x` is the value at the
  -- representative of its class, or zero if that value is zero.
  suffices h_rep : ∀ x : n → 𝔸f E,
      Ψ x = if Ψ (out (x : (n → 𝔸f E) ⧸ U.toAddSubgroup)) = 0 then 0
        else Ψ (out (x : (n → 𝔸f E) ⧸ U.toAddSubgroup)) by
    simpa [funext_iff, mem_box_iff] using h_rep
  intro x
  set q : n → 𝔸f E := out (x : (n → 𝔸f E) ⧸ U.toAddSubgroup)
  have h_class : (q : (n → 𝔸f E) ⧸ U.toAddSubgroup) = x := out_eq _
  split_ifs with h_zero
  · -- `Ψ x ≠ 0` would give `Ψ q = Ψ x ≠ 0`, as `Ψ` is constant on the class.
    by_contra hx
    exact hx ((h_per x hx q (mem_box_iff.mpr h_class)).symm.trans h_zero)
  · exact h_per q h_zero x (mem_box_iff.mpr h_class.symm)

/-- A Schwartz–Bruhat function Ψ above S (instance `hΨ`) lies in a subspace P if each y with
Ψ(y) ≠ 0 has a neighbourhood U such that P contains every coset function `cosetIndicator S t z`,
t an integral idele, whose coset has S-parts in U. -/
lemma mem_of_cosets (P : Submodule ℂ ((n → 𝔸f E) → ℂ))
    (h_small : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ U ∈ nhds y,
      ∀ (t : (𝔸f E)ˣ) (z : n → 𝔸f E), t.val ∈ Ô E →
        (∀ x : n → 𝔸f E, t⁻¹.val • (x - z) ∈ integralBox n S → idem S • x ∈ U) →
        cosetIndicator S t z ∈ P) :
    Ψ ∈ P := by
  -- By compactness of the support one integer `N` makes every coset of `N` times the box through
  -- the support small enough; `Ψ` is constant on these cosets, so it is a finite sum of them.
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set (n → 𝔸f E), IsCompact C ∧
      ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C := hΨ.compact_support
  choose! U hU h_coset_mem using h_small
  have h_nhds (y : n → 𝔸f E) : {x | Ψ x = Ψ y ∧ (Ψ y ≠ 0 → x ∈ U y)} ∈ nhds y :=
    (hΨ.locally_constant.eventually_eq y).and (eventually_imp_distrib_left.mpr (hU y))
  -- Take a Lebesgue entourage `W` for the cover of `C` by these neighbourhoods, and `N ≠ 0` such
  -- that points that differ by an element of `N` times the lattice are `W`-close.
  let uniformSpace : UniformSpace (n → 𝔸f E) := IsTopologicalAddGroup.rightUniformSpace (n → 𝔸f E)
  obtain ⟨W, hW, h_ball_subset⟩ : ∃ W ∈ uniformity (n → 𝔸f E), ∀ x ∈ C, ∃ y : n → 𝔸f E,
      UniformSpace.ball x W ⊆ {z | Ψ z = Ψ y ∧ (Ψ y ≠ 0 → z ∈ U y)} :=
    lebesgue_number_lemma_nhds hC fun y _ ↦ h_nhds y
  obtain ⟨N, hN, h_smul_mem⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ (stdLattice E n).carrier,
      (N : 𝔸f E) • x ∈ {z | ∀ ⦃p : (n → 𝔸f E) × (n → 𝔸f E)⦄, p.2 + -p.1 = z → p ∈ W} :=
    exists_natCast_smul_mem_of_isCompact E isCompact_stdLattice (mem_comap'.mp hW)
  obtain ⟨t, ht⟩ : ∃ t : (𝔸f E)ˣ, (t : 𝔸f E) = N := isUnit_natCast_finAdele hN
  have h_coset_center (q : n → 𝔸f E) (hq : Ψ q ≠ 0) : ∃ y : n → 𝔸f E, ∀ x : n → 𝔸f E,
      t⁻¹.val • (x - q) ∈ integralBox n S →
        Ψ (idem S • x) = Ψ y ∧ (Ψ y ≠ 0 → idem S • x ∈ U y) := by
    obtain ⟨y, hy⟩ : ∃ y : n → 𝔸f E,
        UniformSpace.ball (idem S • q) W ⊆ {z | Ψ z = Ψ y ∧ (Ψ y ≠ 0 → z ∈ U y)} :=
      h_ball_subset _ (h_supp q hq)
    refine ⟨y, fun x hx ↦ hy (h_smul_mem _ hx ?_)⟩
    simp [← ht, mul_left_comm (t : 𝔸f E), sub_eq_add_neg, smul_smul]
  -- Each vector lies in its own coset, so `Ψ` is constant on the cosets through its support.
  have h_mem_self (q : n → 𝔸f E) : t⁻¹.val • (q - q) ∈ integralBox n S := by simp
  have h_per : ∀ x : n → 𝔸f E, Ψ x ≠ 0 → ∀ y : n → 𝔸f E,
      t⁻¹.val • (y - x) ∈ integralBox n S → Ψ y = Ψ x := by
    intro x hx y hy
    obtain ⟨c, hc⟩ := h_coset_center x hx
    rw [← hΨ.idem_smul y, ← hΨ.idem_smul x, (hc y hy).left, (hc x (h_mem_self x)).left]
  obtain ⟨A, hA, h_sum_eq⟩ : ∃ A : Finset (n → 𝔸f E), (∀ q ∈ A, Ψ q ≠ 0) ∧
      Ψ = ∑ q ∈ A, Ψ q • cosetIndicator S t q := hΨ.eq_sum_cosetIndicator t h_per
  rw [h_sum_eq]
  refine sum_smul_mem _ _ fun q hq ↦ ?_
  obtain ⟨y, hy⟩ := h_coset_center q (hA q hq)
  -- `Ψ y = Ψ q`, read at `q` itself, is not zero.
  have hy_ne : Ψ y ≠ 0 := by
    rw [← (hy q (h_mem_self q)).left, hΨ.idem_smul]
    exact hA q hq
  have ht_int : t.val ∈ Ô E := by simp [ht]
  have h_coset : ∀ x : n → 𝔸f E, t⁻¹.val • (x - q) ∈ integralBox n S → idem S • x ∈ U y :=
    fun x hx ↦ (hy x hx).right hy_ne
  exact h_coset_mem y hy_ne t q ht_int h_coset

end

end IsSchwartzBruhat

open scoped _root_.Classical in
/-- The coset functions are Schwartz–Bruhat above `S`. -/
instance instIsSchwartzBruhatCosetIndicator (t : (𝔸f E)ˣ) (z : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ cosetIndicator S t z x := by
  -- `using!`: simp unfolds `boxIndicator` only in the goal, and unfolding it in the term times out.
  simpa [sub_eq_add_neg] using! (isSchwartzBruhat_boxIndicator.comp_add _).comp_mulVec (.scalar _ _)

variable [WeilData E]

namespace IsSchwartzBruhat

include hS in
omit [DecidableEq n] in
/-- For `S` disjoint from its conjugate (hypothesis `hS`) and `Ψ` Schwartz–Bruhat above `S`
(instance `hΨ`), a vector supported on `S` acts on `Ψ` by translation. -/
lemma schrodingerAct_idem (y : n → 𝔸f E) :
    schrodingerAct S (idem S • y) Ψ = fun x : n → 𝔸f E ↦ Ψ (x + y) := by
  -- The phase is `selfDualAddChar E 0 = 1`, as `idem S * star (idem S) = 0`, and `Ψ` only sees the
  -- part at `S`.
  have h_exp (x : n → 𝔸f E) :
      half * star (idem S • y) ⬝ᵥ idem S • (x + (x + idem S • y)) = 0 := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (half * (star y ⬝ᵥ (x + (x + idem S • y)))) * idem_mul_star hS
  have h_part (x : n → 𝔸f E) : Ψ (x + idem S • y) = Ψ (x + y) := by
    rw [← hΨ.idem_smul (x + idem S • y), ← hΨ.idem_smul (x + y), smul_add, smul_add, smul_smul,
      idem_mul_self]
  funext x
  rw [schrodingerAct_apply, h_exp x, map_zero_eq_one, one_mul, h_part x]

include hS in
omit [DecidableEq n] in
/-- Let `E` be a CM number field with Weil data (instances `CMType E`, `WeilData E`; they fix the
character `selfDualAddChar E`), `n` a finite index type and `S` a set of finite places disjoint
from its conjugate (hypothesis `hS`), and let `Ψ` be Schwartz–Bruhat above `S` (instance `hΨ`).
Then a vector supported on the conjugate of `S` acts on `Ψ` by multiplication with a character. -/
lemma schrodingerAct_star_idem_smul (y : n → 𝔸f E) :
    schrodingerAct S (star (idem S) • y) Ψ =
      fun x : n → 𝔸f E ↦ selfDualAddChar E (star y ⬝ᵥ idem S • x) * Ψ x := by
  -- The exponent is `half * idem S * (2 y* x + star (idem S) y* y)`, that is `idem S * y* x`, as
  -- `2 * half = 1` and `idem S * star (idem S) = 0`; `Ψ` does not see `star (idem S) • y`.
  have h_exp (x : n → 𝔸f E) :
      half * star (star (idem S) • y) ⬝ᵥ idem S • (x + (x + star (idem S) • y)) =
        star y ⬝ᵥ idem S • x := by
    simp only [star_smul, star_star, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul]
    linear_combination
      (half * 2 * (star y ⬝ᵥ x) + half * star (idem S) * (star y ⬝ᵥ y)) * idem_mul_self S +
        (half * (star y ⬝ᵥ y)) * idem_mul_star hS + (idem S * (star y ⬝ᵥ x)) * two_mul_half (E := E)
  have h_part (x : n → 𝔸f E) : Ψ (x + star (idem S) • y) = Ψ x := by
    rw [← hΨ.idem_smul (x + star (idem S) • y), ← hΨ.idem_smul x, smul_add, smul_smul,
      idem_mul_star hS, zero_smul, add_zero]
  funext x
  rw [schrodingerAct_apply, h_exp x, h_part x]

/-! ### Translates of the box function span -/

end IsSchwartzBruhat

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vacuum projections and the finite part of the Weil representation

This file studies the projection P^S = `New.Space.projOn` S on the vectors that are vacua above a
set S of finite places. It shows that P^S is a self-adjoint projection and relates it to the
Heisenberg operators and to the Weil representation. It defines the finite part
`New.Space.finitePart` and shows that this subspace is stable under ϱ_f, under the projections and
under the finite unitary group. It also shows that the translates of the vacuum by representatives
modulo Ô^n form an orthonormal spanning family of the finite part.

The Weil representation ω of the adelic unitary group acts on 𝒮(V) = `New.𝒮`, together with the
Heisenberg operators ϱ(y) = `New.Space.ϱ` y. The operators of finite vectors,
ϱ_f = `New.Space.finHeisenbergOp`, are normalised to represent Ô^n = `New.stdLattice`:
ϱ_f(y) = `semichar` y • ϱ(`finVec` y), where finVec y has real part 0 and finite part αy (α the
finite idele of the Weil data) and `semichar` y is a root of unity, and vac = `New.Space.vacElem` is
the vacuum; ψ₀ = `selfDualAddChar E` is a character of 𝔸f E trivial on Ô, `half` is ½, and
`traceOneAdele` t satisfies t + t̄ = 1. For a set S of finite places of E, P^S = `New.Space.projOn`
S is the mean of ϱ_f(`idem` T • y) over y ∈ Ô^n, where `idem` T is the finite adele equal to 1 above
T and 0 elsewhere, for T = S ∪ S̄ = `Set.conjClosure` S; it projects onto the vectors that are vacua
above S. The finite part `New.Space.finitePart` is the span of the ϱ_f-translates of vac.

## Main definitions and results

* `New.Space.omega_projOn`, `New.Space.projOn_omega`: ω(g) commutes with P^S if g is integral on S;
  P^S ω(g) is a scalar on the image of P^S if g is supported above S.
* The finite part is stable under ϱ_f, under the projections `New.Space.projOn` and under the finite
  unitary group (`New.Space.omega_mem_finitePart`). The real vacuum projection `New.Space.projReal`
  fixes it.
* `New.Space.dataInner_finHeisenbergOp_rep_vacElem`, `New.Space.span_finHeisenbergOp_rep_vacElem`:
  the translates of vac by representatives of the classes modulo Ô^n are orthonormal and span the
  finite part.
* `New.Space.exists_eq_smul_omega_vacElem`: a vector of the finite part fixed by the lattice `g Ô^n`
  is a multiple of `ω(g) vacElem`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` and `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

namespace New.Space

/-!
## Projections on vacua above a set of places and at infinity

* `New.Space.projOn_projOn`, `New.Space.dataInner_projOn`, `New.Space.projOn_val`: P^S is a
  self-adjoint projection and multiplies values by an indicator function.

`New.Space.integrated` v f = v ⊗ f = ∫ v(y) ϱ(y) f over real vectors y, for v in Fock space. In the
statements, `v` is a vector of this Fock space. So is `w`, except where it is bound as a finite
place of E (as in `∀ w ∈ S`).
-/

section Projections

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.AddChar _root_.AddChar _root_.Prod _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Gf _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.Fock _root_.GRHReadable.New.stdLattice _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Set.Sum _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) {S : Set (FinPlace E)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (v : Model (realHeisenberg (realSigns E s))) (w : Model (realHeisenberg (realSigns E s)))
  (f f' : 𝒮 V) (L : 𝒮 V →L[ℂ] Y)

/-! ### The projection above a set of finite places -/

/-! ### Real data and the vacuum -/

/-! ### Values of the projection, and the Weil operators on its image -/

/-- Let `g` be an element of the finite adelic unitary group that lies in K_0 = G_f ∩ GL_n(Ô), the
stabiliser of the standard lattice, and has component 1 at every place outside S ∪ S̄. Let `f` in
𝒮(V) be fixed by P^S = `projOn S`, the mean over y in Ô^n of the finite Heisenberg operators ϱ_f at
the part of y above S ∪ S̄. Then ω(g)f = f. -/
lemma omega_eq_self_of_mem_stdLevel {g : Gf E n} {f : 𝒮 V} (hg : g ∈ supportedOn n S)
    (hf_fix : V.projOn S f = f) (hk : g ∈ stdLevel E n) : V.ω g f = f := by
  -- As `g` is integral at every place, ω(g) commutes with P^S; and Δ_f(g⁻¹) = 1.
  calc V.ω g f = V.ω g (V.projOn S f) := by rw [hf_fix]
    _ = V.projOn S (V.ω g f) := V.omega_projOn (fun w _ ↦ mem_stdLevel_iff.mp hk w) f
    _ = f := by
      rw [V.projOn_omega hg hf_fix, finMultiplier_eq_one_of_mem (inv_mem hk), inv_one, one_smul]

end Projections

/-!
## The finite part of the Weil representation

* `New.Space.isLocallyConstant_rho_finVec`, `New.Space.eventually_omega_eq_self`: vectors of the
  finite part are smooth for the finite Heisenberg group and for the finite unitary group.

A point of the unitary group is a pair (infinite, finite), so `V.ω (1, g)` is the action of a finite
point `g`.
-/

section FinitePart

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.stdLattice _root_.IsLocallyConstant _root_.Filter

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {f : 𝒮 V} (x : n → 𝔸f E)

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- The finite part is stable under the projection P^S = `projOn` S. -/
lemma projOn_mem_finitePart {S : Set (FinPlace E)} (hf : f ∈ V.finitePart) :
    V.projOn S f ∈ V.finitePart := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨z, rfl⟩ := h_gen
    -- P^S ϱ_f(z) vac is 0 or ϱ_f(z) vac, as P^S fixes the vacuum.
    rw [V.projOn_finHeisenbergOp V.projOn_vacElem z]
    exact smul_mem _ _ (subset_span ⟨z, rfl⟩)
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
  | smul c f₁ _ h₁ => simpa using smul_mem _ c h₁

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ProductsAndTransport
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of data along a splitting of coordinates, and changes of coordinates

This file forms the product f₁ ⊠ f₂ = `New.Space.boxProd` of data along a splitting of the
coordinates that is compatible with the signs. It also defines the block diagonal embedding
`New.G.blockEmb` of the two unitary groups. It shows that the product is compatible with the
Heisenberg operators, the vacua, the inner products, the insertion of real Fock vectors and the
Weil representation of block diagonal elements. It defines the changes of coordinates
`New.CoordChange` that keep the vacuum, and the transport `New.CoordChange.map` of data along them.
It shows that the transport preserves norms and respects the Heisenberg operators, the vacuum,
the insertion of a real vector, and the Weil representation up to a scalar.

## Main definitions and results

* `New.Space.rho_boxProd`, `New.Space.boxProd_vacElem`, `New.Space.dataInner_boxProd`,
  `New.Space.omega_boxProd`, `New.Space.boxProd_integrated`: the product respects the Heisenberg
  operators, the vacua, the inner products, the Weil representation of block diagonal elements and
  the insertion of real Fock vectors.
* `New.CoordChange.map_rho`, `New.CoordChange.map_vacElem`, `New.CoordChange.map_omega`,
  `New.CoordChange.map_integrated`: transport respects the Heisenberg operators, the vacuum, the
  Weil representation (up to a scalar) and the insertion of a real vector.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.Construction.VacuumProjections` for sources.
-/

noncomputable section

namespace New

/-!
## Products of data along a splitting of the coordinates

The coordinates split by a bijection e : n₁ ⊕ n₂ ≃ n under which the signs `s` become `s₁` followed
by `s₂`.

* `New.G.blockEmb`: the block diagonal embedding of the two unitary groups; it is a closed embedding
  and, for the definite spaces `New.stdSpace`, detects rational points.
* `New.Space.boxProd`: the bounded bilinear product f₁ ⊠ f₂ of data, the product of the underlying
  functions. It respects the Heisenberg operators, the vacua, the inner products, the insertion of
  real Fock vectors and the Weil representation of block diagonal elements. A renaming of the
  coordinates is the case of an empty second summand.
* `New.weilMultiplier_fromBlocks`: the multiplier `New.weilMultiplier` of the Weil representation is
  multiplicative on block diagonal elements.

Throughout, the hypothesis `hs : s ∘ e = s₁ ⊕ᵥ s₂` says that e carries the signs s to s₁ followed by
s₂, and V, V₁, V₂ are spaces with the signs s, s₁, s₂.
-/

/-!
## Changes of coordinates that keep the vacuum

A change of coordinates `New.CoordChange` is a map φ = A × B of adelic vectors whose finite part B
keeps the standard lattice and turns x*x into −x*x, that keeps the vacuum and keeps the bicharacter
β up to an isometric ring endomorphism σ of ℂ (in the uses, the identity or conjugation). The
examples negate a space or move it to the other side of a dual pair. A plain renaming of the
coordinates keeps x*x; it is covered by `New.Space.boxProd`.

* `New.CoordChange.map`, `New.CoordChange.realMap`: the σ-semilinear transport of data and of real
  Fock vectors.
-/

namespace CoordChange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.stdLattice _root_.Complex _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (D : CoordChange E σ s₁ s) {V : Space E n s} {V₁ : Space E n₁ s₁}

/-- In the coordinates `adelicSum`, the vector with real part `0` and finite part `z` is
`finVec z`. -/
lemma adelicSum_equiv_zero_fst {m : Type*} [Fintype m] [DecidableEq m] (r : m → ℤˣ)
    (z : m → 𝔸f E) : (adelicSum E r).equiv (0, z) = finVec z := by
  aesop (add simp adelicSum)

omit [RingHomIsometric σ] in
lemma apply_finVec (x : n → 𝔸f E) : D.φ (finVec x) = finVec (D.finEquiv x) := by
  -- `apply_adelicSum` at a vector with zero real part; `realEquiv` keeps `0`.
  rw [← adelicSum_equiv_zero_fst s x, D.apply_adelicSum, map_zero, adelicSum_equiv_zero_fst]

/-! ### Transport of data -/

/-- For a vacuum-preserving change of coordinates D with underlying map φ, the induced map from
𝒮(V₁) to 𝒮(V) intertwines the Heisenberg operators: it sends ϱ(φx)f to ϱ(x) applied to the
image of f, for all x and f. -/
lemma map_rho (x : n → 𝔸 E) (f : 𝒮 V₁) : D.map (V₁.ϱ (D.φ x) f) = V.ϱ x (D.map f) := by
  -- At a point `z` both sides are `β x z` times `σ` of the value of `f` at `D.φ (z - x)`. `erw`:
  -- elements of `𝒮 V` are those of the Heisenberg model only after unfolding, so
  -- `heisenbergOp_apply` and `transport_apply` do not apply by `rw`; they fire on both sides.
  refine ext fun _ ↦ ?_
  repeat erw [heisenbergOp_apply, transport_apply]
  simp [beta_phi]

/-- Let φ be a vacuum-preserving change of coordinates with twist σ. If φ(gx) = g₁φ(x) for all x and
σ(Δ(g₁)) = c·Δ(g), then (ω(g₁)f)^φ = c·ω(g)(f^φ) for all f in 𝒮(V₁), where f^φ = `D.map f` and
Δ = `New.weilMultiplier`. -/
lemma map_omega {g : G E s} {g₁ : G E s₁}
    (h_phi_mulVec : ∀ x : n → 𝔸 E, D.φ (g.adeleMatrix *ᵥ x) = g₁.adeleMatrix *ᵥ D.φ x)
    {c : ℂ} (hc : σ (weilMultiplier g₁) = c * weilMultiplier g) (f : 𝒮 V₁) :
    D.map (V₁.ω g₁ f) = c • V.ω g (D.map f) := by
  -- The left side at `x` is `σ` of the value of `ω(g₁) f` at `D.φ x`, the right side `c` times
  -- the value of `ω(g) (D.map f)` at `x`. (`erw`: as in `map_rho`, the lemmas about the Heisenberg
  -- model apply to `𝒮 V` only after unfolding.)
  refine ext fun x ↦ ?_
  show σ ((V₁.ω g₁ f).val (D.φ x)) = c * (V.ω g (D.map f)).val x
  -- write both values at `x` as `weilMultiplier` times an integral
  repeat erw [Space.ω, weilRep, IsVacuum.smul_apply, integrated_apply_eq_integral]
  -- substitute `D.φ` in the integral on the left: `σ (∫ F) = ∫ σ ∘ F ∘ D.φ` for every `F`, and
  -- `σ (e (D.φ x)) = e x` for the vacuum `e`
  have h_val (y : n → 𝔸 E) : (D.map (V := V) f).val y = σ (f.val (D.φ y)) := transport_apply ..
  simp [hc, ← h_phi_mulVec, ← map_sub, beta_phi, mul_assoc, h_val,
    map_integral_and_map_vacuum D.beta_phi D.vacuumFn_apply]

/-- For a change of coordinates with archimedean part A and twist σ, the continuous σ-semilinear
map from the Fock space of signs s₁ to that of signs s sending v to σ∘v∘A. -/
def realMap :
    Model (realHeisenberg (realSigns E s₁)) →SL[σ] Model (realHeisenberg (realSigns E s)) :=
  IsVacuum.transport D.beta_realEquiv D.vac_realEquiv

/-- Transport respects the insertion of a real vector: the transport of v ⊗ f is the transported
Fock vector `D.realMap v` inserted into the transport of f. -/
lemma map_integrated (v : Model (realHeisenberg (realSigns E s₁))) (f : 𝒮 V₁) :
    D.map (V₁.integrated v f) = V.integrated (D.realMap v) (D.map f) := by
  refine ext fun x ↦ ?_
  -- write both values at `x` as integrals over real vectors and substitute `A = D.realEquiv` on the
  -- left: `σ (∫ F) = ∫ σ ∘ F ∘ A` for every `F` (`erw` as in `map_rho`)
  erw [transport_apply, ← valueAt_apply, map_integrated_eq_integral,
    (map_integral_and_map_vacuum D.beta_realEquiv D.vac_realEquiv).1, ← valueAt_apply,
    map_integrated_eq_integral]
  -- the integrands agree: `D.φ` acts on a real vector `y` by `A`, and `D.map` respects `ϱ`
  congr! 2 with y
  erw [← map_rho, apply_adelicSum]
  -- both sides are `σ (v (A y))` times `σ` of the value of `ϱ(A y) f` at `D.φ x`
  aesop

/-- For a bijection e, units u_i of a topological ring R and a continuous involution `star`,
the topological additive isomorphism sending x to (u_i · star x_{e(i)})_i. -/
def starCoordEquiv {ι κ R : Type*} [Ring R] [TopologicalSpace R] [ContinuousMul R] [StarRing R]
    [ContinuousStar R] (e : κ ≃ ι) (u : κ → Rˣ) :
    (ι → R) ≃ₜ+ (κ → R) where
  toFun x i := u i * Star.star x (e i)
  invFun x := Star.star (fun i ↦ (u i)⁻¹ * x i) ∘ e.symm
  left_inv x := by aesop
  right_inv x := by aesop
  map_add' x y := by aesop

end CoordChange

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

Let ω₀ = `New.Fock.realWeil` be the Weil representation of U(ε) on the Fock space. Let u be block
diagonal with respect to labels d, and let P, Q be harmonic: ∂_i∂_j kills them whenever d_i = d_j
and ε_i ≠ ε_j. Then the coefficient ⟨v_Q, ω₀(u) v_P⟩ is an inner product after a linear
substitution, divided by the determinant of the negative block of u. The dual pair U(ε) × U(ε′) acts
on the Fock space of R × C matrices, and the pulled-back, det-twisted Weil representations of the
two factors form an oscillator pair.

## Main definitions and results

* `New.Fock.complexLinearPart`: the matrix formed from the positive block of u and the conjugate of
  its negative block; it is invertible.
* `New.Fock.fockMatrixCoeff_eq_fockInner`: the coefficient is an inner product after a linear
  substitution (`New.linSubst`), divided by the determinant of the negative block of u.
* `New.Fock.detTwist`: the Weil representation `New.Fock.realWeil` pulled back along a homomorphism
  f and twisted by det^γ; `New.Fock.isUnitaryRep_detTwist`, `New.Fock.isDerivedAction_detTwist`,
  `New.Fock.fockInner_detTwist_pos` give unitarity with polynomial growth of the operator norm
  (`New.IsUnitaryRep`), the derivative (`New.IsDerivedAction`) and positivity at positive definite
  elements.
* `New.OscillatorRep`, `New.OscillatorPair`: these three properties as a structure, for U(ε) acting
  on the Fock space of an arbitrary dual-pair datum `T : New.FockDualPair ε ε' ι`, and for commuting
  actions of U(ε) and of U(ε′) (the latter via `T.swap`).
* `New.Fock.oscillatorPair_detTwist`: the twisted left and right actions on matrices form such a
  pair.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(ε) of the diagonal matrix diag(ε).
* `New.Fock.fockInner`: the bounded sesquilinear form (c, c′) ↦ ∫ c̄ c′ on the Fock space,
  conjugate-linear in the first variable.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.Fock.fockMatrixCoeff`: the coefficient ⟨v_Q, ω₀(u) v_P⟩, written `fockMatrixCoeff u Q P`.
* `New.Fock.weilDeriv`: the derivative of `New.Fock.realWeil` on polynomials, the linear map u ↦ Σ
  u_ab A_a B_b, where (A_a, B_a) is (X_a, ∂_a) if ε_a = 1 and (−∂_a, X_a) otherwise; A_a is
  `raiseOp ε a` and B_a is `lowerOp ε a`.

## Relation to the literature

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). Here the
space is the L¹ (Feichtinger) space of vacuum coefficients rather than the Hilbert Fock space, and
weighted moments replace Schwartz seminorms. This file treats unitarity, growth, the derivative and
the coefficients between harmonic polynomials. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).
-/

/-!
## Matrix coefficients between harmonic polynomial vectors

The identities `New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`, which
move `raiseOp` and `lowerOp` from one polynomial of a coefficient to the other, are solved for a
factor X_j on the left (`New.Fock.fockMatrixCoeff_X_mul`). Induction by Euler's identity
(`New.Fock.harmonic_induction`) then reduces `New.Fock.fockMatrixCoeff_eq_fockInner` to the overlap
of the vacuum with its image.
-/

namespace New.Fock

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- The entry of `complexLinearPart u` at (i, j) is u_ij if both signs are positive, its conjugate
if both are negative, and zero if the signs differ. -/
lemma complexLinearPart_apply (i j : ι) :
    complexLinearPart u i j =
      if ε i = ε j then
        (if ε i = 1 then (u : Matrix ι ι ℂ) i j else star ((u : Matrix ι ι ℂ) i j))
      else 0 := by
  obtain hi | hi := units_eq_one_or (ε i) <;> obtain hj | hj := units_eq_one_or (ε j) <;>
    simp [complexLinearPart, posProj, hi, hj]

/-- The determinant of `complexLinearPart u` is the conjugate of the determinant of the negative
block of u (`New.Fock.realMultiplier`) times the principal minor of u on the indices whose sign is
not −1, that is, the determinant of the positive block. -/
lemma det_complexLinearPart :
    (complexLinearPart u).det =
      realMultiplier u * principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ¬ε i = -1 := by
  have h_block (i : ι) (hi : ¬ε i = -1) (j : ι) (hj : ε j = -1) : complexLinearPart u i j = 0 := by
    simp [complexLinearPart_apply, hj, hi]
  rw [twoBlockTriangular_det _ _ h_block, realMultiplier, principalMinor, principalMinor,
    RingHom.map_det]
  congr 2 <;> ext ⟨i, hi⟩ ⟨j, hj⟩
  · simp [toSquareBlockProp, complexLinearPart_apply, hi, hj]
  · simp [toSquareBlockProp, complexLinearPart_apply, units_ne_iff_eq_neg.1 hi,
      units_ne_iff_eq_neg.1 hj]

end New.Fock

/-!
## Oscillator pairs on the Fock space of matrices

The dual pair U(ε) × U(ε′) acts on the Fock space `New.Fock.fockSpace` of R × C matrices, with sign
ε_r ε′_c at the entry (r, c).
-/

namespace New.Fock

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Kronecker _root_.MatrixOrder _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Algebra.TensorProduct _root_.NonUnitalStarAlgHom _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (ε : R → ℤˣ)
  (ε' : C → ℤˣ)

/-! ### The twisted Weil representation -/

/-- The matrix of `pairHom ε ε' (g, h)` is `h ⊗ₖ g⁻¹ᵀ`. -/
lemma coe_pairHom (g : USign ε') (h : USign ε) :
    (pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ) =
      (h : Matrix R R ℂ) ⊗ₖ (g : Matrix C C ℂ)⁻¹ᵀ := by
  simp [pairHom]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

variable {f : USign ε →* USign ε'} {γ : ℤ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ι → ℤˣ} (T : FockDualPair ε ε' ι)
  (π : USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-! ### Oscillator pairs -/

/-! ### The left and right actions on matrices -/

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ε : R → ℤˣ}
  {ε' : C → ℤˣ}

/-- Let R, C be finite and g a complex R × R matrix. The `principalMinor` (determinant of the
principal submatrix) of `g ⊗ₖ 1` on the indices in R × C satisfying `p` is the product over the
columns `c` of the principal minors of `g` on the rows `r` with `p (r, c)`. -/
lemma principalMinor_kronecker_one (g : Matrix R R ℂ) (p : R × C → Prop) [DecidablePred p] :
    principalMinor (g ⊗ₖ 1) p = ∏ c : C, principalMinor g fun r : R ↦ p (r, c) := by
  -- `g ⊗ₖ 1` is block diagonal with all blocks equal to `g`; swap the two indices.
  rw [kronecker_one, ← principalMinor_submatrix (Equiv.prodComm C R)]
  exact principalMinor_blockDiagonal _ _

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsSchwartzBruhat end GRHReadable.New.IsSchwartzBruhat
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data named by Schwartz–Bruhat functions: Heisenberg laws, transport, Weil action

Let S be a set of finite places disjoint from its conjugate S̄. A Schwartz–Bruhat function Ψ above S
names an operator `V.schrodingerOp S Ψ` on 𝒮(V). The box function names the projection P^S =
`New.Space.projOn` S. Its translates name Heisenberg translates ϱ(αy₊) P^S of it, with α the finite
idele of `New.WeilData`. Naming is compatible with products of data. For general g, Ψ is composed
with g_f⁻¹ and the vector also changes.

## Main definitions and results

* `New.Space.schrodingerOp`: sends ∑ c_y (translate of the indicator by y) to the operator ∑ c_y
  ϱ(αy₊) P^S, with y₊ the part of y above S ∪ S̄ and P^S = `New.Space.projOn` S.
* `New.Space.rho_schrodingerOp`: naming is equivariant for the Heisenberg operators of the parts of
  vectors above S ∪ S̄.
* `New.Space.dataInner_schrodingerOp`: the inner product of two named vectors factors.
* `New.Space.schrodingerOp_union`: for disjoint `S`, `T` with `S ∪ T` disjoint from its conjugate, a
  product of functions names the composite.
* `New.Space.omega_schrodingerOp`: for any `g`, `ω g (schrodingerOp Ψ f) = schrodingerOp (Ψ ∘ g_f⁻¹)
  u`, where `u` is `ω g` applied to the name of the box function composed with `g_f`, and `u` is
  fixed by `V.projOn S`.
* `New.Space.omega_schrodingerOp_of_mem_supportedOn`: `g` supported on `S ∪ S̄` acts by
  `Ψ ↦ Ψ ∘ g⁻¹`, times the conjugate of `New.chiAdelic` at the `S`-part of `det g`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.ϱ`: the Heisenberg operator of an adelic vector `y` on `𝒮 V`.
* `New.Space.projOn`: the operator P^S on 𝒮(V), the mean over y in Ô^n of the finite Heisenberg
  operators `New.Space.finHeisenbergOp` at the part of y above S ∪ S̄ (`S.conjClosure`).
* `New.localInner`: the integral of conj(Ψ) Ψ′ over the finite adelic vectors integral off S,
  normalised so that Ô^n has mass one.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Naming vectors by Schwartz–Bruhat functions at split places

Transfer from the Schrödinger model at a set S of finite places to the space 𝒮(V) of the Weil
representation. The Heisenberg group acts on functions above S by `New.schrodingerAct`. For S
disjoint from its conjugate, a Schwartz–Bruhat function above S (`New.IsSchwartzBruhat`) is a
combination of translates of the indicator `New.boxIndicator` of the vectors integral on S.

`New.idem` S is the idempotent of S in the finite adeles. `New.finVec` y is the adelic vector with
finite part αy and zero real part.
-/

namespace New.Space

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ Ψ' : (n → 𝔸f E) → ℂ}

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- Naming ignores the projection P^S = `New.Space.projOn` S: `V.schrodingerOp S Ψ` takes the same
value at `P^S f` as at `f`. -/
lemma schrodingerOp_projOn (f : 𝒮 V) :
    V.schrodingerOp S Ψ (V.projOn S f) = V.schrodingerOp S Ψ f := by
  simp [schrodingerOp, ← projOn_union, heisenbergCombination, Finsupp.sum]

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

end New.Space

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

/-! ## The Weil action on names and names over disjoint sets of places -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-- For a uniformiser ϖ of E_w and a set s of indices, the diagonal matrix with ϖ on s and 1
elsewhere lies in the double coset `New.basicDoubleCoset` with j = #s, and the kernel of its
reduction has dimension #s. -/
lemma diagGL_mem_basicDoubleCoset (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    diagGL (fun i : n ↦ if i ∈ s then ϖ else 1) ∈ basicDoubleCoset n w #s ∧
      finrank (ResField w) (residueKer (diagGL fun i : n ↦ if i ∈ s then ϖ else 1).val) = #s :=
  ⟨diagGL_ite_mem_basicDoubleCoset hϖ s, finrank_residueKer_diagGL hϖ s⟩

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

section PrincipalLevelCriteria

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued

namespace New

variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [Fintype n'] {a : 𝓞 E}

/-- Let `g` be in `New.stdLevel E n`. The `(i, j)` entry of `g - 1` lies in the `Ô`-ideal generated
by `a` if and only if a local condition holds at every finite place `u` with `a ∈ u`. The condition
is that the valuation of the `(i, j)` entry of `g_u - 1` is at most the valuation of `a` at `u`. -/
lemma sub_one_mem_span_iff_atPlace {g : Gf E n} {i j : n} (hg : g ∈ stdLevel E n) :
    ((g : Matrix n n (𝔸f E)) - 1) i j ∈ Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a ↔
      ∀ u : FinPlace E, a ∈ u.asIdeal → v (((g.atPlace u).val - 1) i j) ≤ u.intValuation a := by
  -- The entries of `g - 1` are integral, so only the places that divide `a` are left to test.
  refine mem_span_iff_valuation_le.trans ?_
  have h_int_entry : ((g : Matrix n n (𝔸f E)) - 1) i j ∈ Ô E := by
    aesop (add simp [mem_stdLevel, Matrix.one_apply])
  refine (and_iff_right h_int_entry).trans (forall₂_congr fun u _ ↦ ?_)
  -- At `u`, the entry of `g - 1` is the entry of `g_u - 1`.
  aesop (add simp Matrix.one_apply)

/-- Suppose that for every place `w` in `S`, neither `w` nor its conjugate `star w` contains `a`.
Then every element of `New.stdLevel E n` lying in `New.Gf.supportedOn n S` lies in
`New.principalLevel n a`. -/
lemma inf_supportedOn_le_principalLevel {S : Set (FinPlace E)}
    (h_not_mem : ∀ w ∈ S, a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal) :
    stdLevel E n ⊓ Gf.supportedOn n S ≤ principalLevel n a := by
  intro g ⟨h_int, h_supp⟩
  refine ⟨h_int, fun i j ↦ ?_⟩
  rw [← mem_span_singleton_iff_exists_mul, sub_one_mem_span_iff_atPlace h_int]
  -- A place that divides `a` lies outside `S ∪ S̄`, so the component of `g` there is `1`.
  intro u hu
  have hu_star : star u ∉ S := fun hu_S ↦ (h_not_mem _ hu_S).right (by rwa [star_star])
  simp [Gf.mem_supportedOn.mp h_supp u (fun hu_S ↦ (h_not_mem u hu_S).left hu) hu_star]

end New

end PrincipalLevelCriteria

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable (n w) in
/-- The subgroup of K₀ of elements whose components away from w and w̄ are 1. -/
noncomputable abbrev maxCompactAt : Subgroup (Gf E n) := stdLevel E n ⊓ supportedOn n {w}

/-- The Hecke operator `T_{w,j}` at a split place `w`: the operator of the double coset of
`diag (ϖ 1_j, 1)` in `GL_n(E_w)`, acting through the embedding `ofSplitPlace hw` of `GL_n(E_w)` in
the finite adelic unitary group. -/
noncomputable def heckeSplit (hw : w.IsSplit) (j : ℕ) : Module.End A W :=
  heckeGL (π.comp (ofSplitPlace hw)) j

/-- `T_{w,j}` is the operator `New.heckeFun` of the indicator function of the double coset. -/
lemma heckeSplit_eq_heckeFun (hw : w.IsSplit) (j : ℕ) :
    heckeSplit π hw j =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w) ((basicDoubleCoset n w j).indicator 1) :=
        rfl

/-- For a representation π of G_f, the vectors spherical at w: those fixed by all elements of K₀
whose components away from w and w̄ are 1. -/
noncomputable abbrev sphericalAt (w : FinPlace E) : Submodule A W := levelSpace π (maxCompactAt n w)

variable {π} {σ : A →+* A}

/-- At a split place, spherical means fixed by `GL_n(O_w)` acting through `New.ofSplitPlace`. -/
lemma mem_sphericalAt_iff (hw : w.IsSplit) :
    v ∈ sphericalAt π w ↔ v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
  simp [inf_comm (stdLevel E n), ← range_ofSplitPlace hw]

/-- A semilinear map `L` that intertwines, on `v`, the actions of the elements supported at
`w, w̄` intertwines the Hecke operators `T_{w,j}` on `v`. -/
lemma map_heckeSplit (hw : w.IsSplit) (j : ℕ) (L : W →ₛₗ[σ] W')
    (hL : ∀ g ∈ supportedOn n {w}, L (π g v) = π' g (L v) := by tauto) :
    L (heckeSplit π hw j v) = heckeSplit π' hw j (L v) := by
  -- The operator is a finite sum, with coefficients `0` or `1`, of elements supported at `w, w̄`.
  simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, map_indicator, hL]

/-- An element with component 1 at `w` (hence at `w̄`) commutes with `T_{w,j}` on every vector. -/
lemma heckeSplit_comm_of_trivialOn (hw : w.IsSplit) (j : ℕ) {g : Gf E n}
    (hg : g ∈ trivialOn n {w}) :
    π g (heckeSplit π hw j v) = heckeSplit π hw j (π g v) := by
  -- An element trivial at `w, w̄` commutes with every element supported there.
  refine map_heckeSplit hw j (π g) fun k hk ↦ ?_
  have h_comm : Commute k g := commute_supportedOn_trivialOn hk hg
  calc π g (π k v) = π (g * k) v := by rw [map_mul, Module.End.mul_apply]
    _ = π (k * g) v := by rw [h_comm.eq]
    _ = π k (π g v) := by rw [map_mul, Module.End.mul_apply]

/-! ### The operators on spherical vectors -/

/-- On a spherical vector, `T_{w,j}` commutes with every element that is integral at `w`. -/
lemma heckeSplit_comm_of_atPlace_mem (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w)
    {g : Gf E n} (hg : g.atPlace w ∈ localIntGL n w) :
    heckeSplit π hw j (π g v) = π g (heckeSplit π hw j v) := by
  -- Write `g = g / k * k` with `k = ofSplitPlace hw (g.atPlace w)`, so that `g / k` is trivial at
  -- `w`. Then `k` fixes both `v` and `heckeSplit π hw j v`, and `g / k` commutes with the operator.
  set k : Gf E n := ofSplitPlace hw (g.atPlace w) with hk
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  have h_off : g / k ∈ trivialOn n {w} := by simp [trivialOn, hk]
  have h_fix : π k v = v := by simpa using mem_levelSpace.mp h_sph ⟨_, hg⟩
  have h_T_sph : heckeSplit π hw j v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
    rw [heckeSplit_eq_heckeFun]
    exact (isHeckeFunction_basicDoubleCoset j).heckeFun_mem h_sph
  have h_fix_T : π k (heckeSplit π hw j v) = heckeSplit π hw j v := by
    simpa using mem_levelSpace.mp h_T_sph ⟨g.atPlace w, hg⟩
  have h_g (x : W) : π g x = π (g / k) (π k x) := by
    rw [← Module.End.mul_apply (π (g / k)) (π k), ← map_mul, div_mul_cancel]
  calc heckeSplit π hw j (π g v) = heckeSplit π hw j (π (g / k) v) := by rw [h_g, h_fix]
    _ = π (g / k) (heckeSplit π hw j v) := (heckeSplit_comm_of_trivialOn hw j h_off).symm
    _ = π g (heckeSplit π hw j v) := by rw [h_g, h_fix_T]

/-- Let w be split, K a subgroup of K₀ and χ a character of K. If v is spherical at w and of
level (K, χ), then T_{w,j} v is of level (K, χ). -/
lemma heckeSplit_mem_levelSpace (hw : w.IsSplit) (j : ℕ) (hv : v ∈ sphericalAt π w)
    {K : Subgroup (Gf E n)} {χ : K →* A} (hK : K ≤ stdLevel E n) (hv_eigen : v ∈ levelSpace π K χ) :
    heckeSplit π hw j v ∈ levelSpace π K χ := by
  -- Elements of `K` are integral at `w`, so on `v` they commute with the operator.
  refine mem_levelSpace.mpr fun k ↦ ?_
  have hk_int : (k : Gf E n).atPlace w ∈ localIntGL n w := mem_stdLevel_iff.mp (hK k.prop) w
  calc π k (heckeSplit π hw j v) = heckeSplit π hw j (π k v) :=
        (heckeSplit_comm_of_atPlace_mem hw j hv hk_int).symm
    _ = χ k • heckeSplit π hw j v := by rw [mem_levelSpace.mp hv_eigen k, map_smul]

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
-- module Solutions.GRHReadable.New.UpperBound.Objects.InsertBlock
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Inserting a block into a parameter

The parameters of all chains and grids of spaces are built in one way. There are a stem and a finite
set C of centres, each with a length and a kind, down or up. For B ⊆ C the vector λ⁺_B consists of
the stem and the blocks c + [l_c], c ∈ B, and the sign of an entry is −1 to the power of the number
of centres outside B that are down and above it or up and below it. The parameter λ_B is λ⁺_B
lowered by ½ or by 0, as the parity of the rank requires. Everything is at one infinite place, and
entries are doubled.

* `New.CentreSystem`, `New.CentreSystem.IsSeparated`, `New.CentreSystem.IsParam`: the data, the
  conditions on parities and distances, and the parameter λ_B on a space with these signs, up to a
  common sign σ.
* `New.CentreSystem.IsParam.isBlockRule_insert_of_down`,
  `New.CentreSystem.IsParam.isBlockRule_neg_insert_of_up`: the parameters before and after the
  insertion of a block correspond (`New.IsBlockRule`): the parameters themselves for a down centre,
  their negatives for an up centre.

Notions from other files:
* `HCParam s`: integer vectors l = 2λ indexed by the coordinates of a space with signs s.
* `HCParam.HasGap l h`: the entries of λ are distinct and lie in (n − 1)/2 + ℤ, n the rank, and
  entries at coordinates of opposite signs are at least h apart.
* `centredBlock e d`: the doubled entries of e + [d], where [d] = ((d−1)/2, (d−3)/2, …, (1−d)/2).
* `IsBlockRule γ γ' l l'`, for spaces of ranks n, n': both parameters have a large gap; after
  shifting λ by n'/2 − γ' and λ' by n/2 − γ, the longer one is the shorter one together with a block
  centred at 0; and the two coordinates of a common shifted entry have equal signs if the entry is
  positive and opposite signs if it is negative.
-/

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace CentreSystem

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- Let X be separated with bound h (`IsSeparated h`), B ⊆ `X.centres`, c a centre outside B with
`X.isUp c = false`, B' = B ∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of
ranks `card n`, `card n'`. Here λ_B is the stem of X together with the blocks of the centres in B,
lowered by ½ or 0. If h ≥ 500(`card n` + `card n'`)³, then l and l' satisfy the block rule with
γ = `X.centre c` + ⌊`card n`/2⌋ and γ' = `X.centre c` + ⌊`card n'`/2⌋. -/
theorem IsParam.isBlockRule_insert_of_down {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_down : X.isUp c = false) :
    IsBlockRule (X.centre c + (card n : ℤ) / 2) (X.centre c + (card n' : ℤ) / 2) l l' := by
  subst h_insert
  obtain ⟨h_entries, h_signs⟩ := hl.image_eq_union_and_sign_ne_iff hl' hX hB hc hcB
  rw [isBlockRule_iff_of_character (hl.card_le_card_insert hl' hcB) rfl rfl]
  refine ⟨(hl.hasGap hX hB).mono h_gap, (hl'.hasGap hX (insert_subset hc hB)).mono h_gap,
    h_entries, fun x r h_eq ↦ ?_⟩
  -- For a down centre, c counts for the entries below it.
  simp [h_signs x r h_eq, CountsFor, h_down]

/-- Let X have separation h, let B be a set of its centres, c a centre outside B that is up, B' = B
∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of ranks n, n', where λ_B is the
stem with the blocks of B, lowered by ½ or 0. If h ≥ 500(n + n')³, then −l and −l' satisfy the block
rule with γ = −c + ⌈n/2⌉, γ' = −c + ⌈n'/2⌉: both have the gap 500(n + n')³, the shifted entries of
−l' are those of −l and a block centred at 0, and the coordinates of a common shifted entry have
equal signs if it is positive and opposite signs if it is negative. -/
theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.centre c + ((card n : ℤ) + 1) / 2) (-X.centre c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by
  subst h_insert
  obtain ⟨h_entries, h_signs⟩ := hl.image_eq_union_and_sign_ne_iff hl' hX hB hc hcB
  rw [isBlockRule_iff_of_character_conj (hl.card_le_card_insert hl' hcB) rfl rfl]
  refine ⟨((hl.hasGap hX hB).mono h_gap).neg,
    ((hl'.hasGap hX (insert_subset hc hB)).mono h_gap).neg, ?_, fun x r h_eq ↦ ?_⟩
  · have h_neg : (univ.image fun r : n' ↦ l' r + (card n : ℤ) % 2).image Neg.neg =
        (univ.image fun x : n ↦ l x + (card n' : ℤ) % 2).image Neg.neg ∪
          centredBlock (-X.centre c) (card n' - card n) := by
      rw [h_entries, image_union, image_neg_centredBlock]
    simpa only [image_image, Function.comp_def, neg_add, sub_eq_add_neg, Pi.neg_apply,
      centredBlock] using h_neg
  · change -l x - (card n' : ℤ) % 2 = -l' r - (card n : ℤ) % 2 at h_eq
    change s x ≠ t r ↔ -l x - (card n' : ℤ) % 2 < 2 * -X.centre c
    -- For an up centre, c counts for the entries above it.
    simp only [h_signs x r (by omega), CountsFor, h_up, ite_eq_left]
    omega

end CentreSystem

end New
end GRHReadable
end


