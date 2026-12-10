-- Prove2me | Definitions.hex_a9.hex_07.Def_GRHReadableT112
-- name    : GRHReadableT112
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:35:18.426107+00:00
-- url     : https://prove2.me/theorems/a907049e-1656-5ff2-8fb4-9267e36cc935
-- title:
--   Definitions bundle GRHReadableT112 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 57 declarations of that development: 3 definitions, 1 instance and 53 theorems. The definitions and types are `GRHReadable.New.Floors.PlaceData.formIntegrandL1Norm`, `GRHReadable.New.Floors.inducedLength`, `GRHReadable.New.Floors.realDepth`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Weil.Periods.Grading`, `New.Appendix.DiscreteSeries.Localization`, `New.Appendix.DiscreteSeries.Periods`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Depth`, `New.Spanning.Frames.Gains`, `New.Spanning.Frames.Levels`, `New.Spanning.Frames.OneFrame`, `New.Spanning.Frames.RealBandLimits`, `New.Spanning.Frames.RealPlaceGauge`, `New.Spanning.Frames.RealShells`, `New.Spanning.Frames.Shells`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT095`, `GRHReadableT096` and `GRHReadableT097` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT130` and `GRHReadableT131`; the proofs of `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`, `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_places`, `GRHReadable.New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`, `GRHReadable.New.Filling.sum_norm_reducedCharMean_sq_le`, `GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le`, `GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top` and `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_4a.hex_92.Def_GRHReadableT096
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Graded hermitian spaces X ⊕ J_s, Bessel subgroups, the map T, and c_λ in a frame

A hermitian space `V = X ⊕ J_s` is presented (`New.Grading`) as a space `X` with an orthonormal
basis plus a string of `s` vectors with antidiagonal Gram matrix, whose entries are 1 except `-N`
for the middle vector (`N = N̄ ≠ 0`). The weight, also called grade, is `0` on `X` and `s - 1 - 2i`
on the `i`-th string vector. The grading defines three objects in `U(V)(𝔸)`: the unipotent subgroup
`New.Grading.unipotent`, which raises weights; the embedding `New.Grading.inclX` of `U(X)`; and the
Bessel subgroup `New.Grading.besselGroup`. These are described by matrix entries in rational
coordinates. For a second graded space `V' = X' ⊕ J_(s-1)` the map `T : V → V'`
(`New.Grading.stringMap`) is studied, and separately the matrix coefficient c_λ of a discrete series
is transported to `U(J)` through a frame.

## Main definitions and results

* `New.Grading`: a presentation of `V` in this form, with a constant `genericConst` for the generic
  character.
* `New.Grading.stringMap`: the map between two graded spaces that kills `X` and sends each string
  vector to a multiple of the string vector with the same number (to `0` if there is none). It has
  degree at least `-1` when `s' = s - 1`. `New.Grading.AgreesWithStringMap` is partial agreement
  with it.
* `New.Grading.besselProj`, `New.Grading.exists_besselGroup_proj`,
  `New.Grading.exists_unipotent_mul_inclX`: taking the X-block is a homomorphism from
  `New.Grading.besselGroup` onto U(X) with kernel `New.Grading.unipotent`, split by
  `New.Grading.inclX`.
* `New.isIdempotentKernel_dsCoeffInFrame`: for λ with a large gap, the formal degree times
  `New.HCParam.dsCoeffInFrame l` is an idempotent kernel on `U J` (Schur orthogonality).
* `New.Grading.hasDegreeGe_zero_mul_stringMap_mul_sub`: the Bessel subgroups
  `New.Grading.besselGroup` of both spaces fix `T` modulo degree at least `0`.
* `New.Grading.formAdjoint_stringMap_mul_stringMap_eq_shift`,
  `New.Grading.stringMap_mul_formAdjoint_stringMap_eq_shift`: `T† T` is the shift
  `New.Grading.shift` of `V`, and `T T†` is that of `V'` when the two constants agree;
  `New.Grading.formAdjoint_stringMap_mul_stringMap` states both.

Notions from other files:
* `New.Space`: a hermitian space with a point: a matrix J over E and an x in GL_n(𝔸) such that xᴴJx
  is diag(ε) at the infinite places and 1 at the finite places. `V.Γ` is the group of g whose matrix
  in rational coordinates has entries in E; `New.stdSpace E X` is the definite space on X with point
  1.
* `New.𝔸`: the adele ring of the CM field E, as the product of ℂ^f (one copy of ℂ for each infinite
  place) and the finite adeles.
* `New.G`: the adelic unitary group G = G_∞ × G_f of the form diag(ε) at the infinite places and 1
  at the finite places; `g.adeleMatrix` is the adelic matrix of g.
* `New.IsHermitianInvolution J`: the complex matrix J satisfies J* = J and J² = 1.
* `New.HCParam.HasLargeGap`, `New.HCParam.formalDegree`: for l = 2λ and signs ε on n indices, the
  condition that λ has gap 500n³+A for a natural number A, and the reciprocal of the integral of
  |c_λ|² over U(diag ε) for the compact dual measure.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` and `Lib.DiscreteSeries.CuspKernel` for sources.

Part of a known construction: adelic points of unitary groups in rational coordinates. See
`Lib.Adelic.Unitary.WeakApproximation`.
-/

noncomputable section

/-!
## Gradings X ⊕ J_s of a hermitian space and their subgroups

All matrix conditions are in rational coordinates (`New.Space.ratCoordMatrix`).
-/

/-!
## Degrees of matrices and entrywise membership in the subgroups

* `New.HasDegreeGe`: a matrix raises weights by at least `d`; degrees add (`New.HasDegreeGe.mul`).
-/

/-!
## The map T, the shift and the string reversal

* `New.Grading.stringReversal`: the involution of the indices that fixes `X` and reverses the
  string.
-/

/-!
## Adjoints in graded coordinates and the projection to U(X)

Matrix computations in a space presented as X plus a string (`New.Grading`).

* `New.Grading.formAdjoint_apply`: the entries of the adjoint `New.Space.formAdjoint` of an adelic
  matrix.
-/

/-!
## Rational coordinates of finite adelic points; finite Bessel subgroups

Points of the adelic group of a space `V = (J, x)` are matrices preserving
the standard form of signs `ε`;
`V.ratCoordMatrix g = x g x⁻¹` is the matrix in rational coordinates, and `New.Space.xFin` the
finite part of `x`.

* `New.Grading.besselFin`, `New.Grading.inclXFin`: for `V` presented as `X` plus a string
  (`New.Grading`), the finite parts of the Bessel subgroup `New.Grading.besselGroup` and of the
  embedding `New.Grading.inclX` of `U(X)`.
-/

/-!
## c_λ on U(J) through a frame

The matrix coefficient c_λ = `New.HCParam.dsCoeff` (`l = 2λ`) of a discrete series is defined on
the unitary group `New.USign ε` of the diagonal form with signs `ε`. Let `J` be a hermitian
involution and `p` a frame (`New.DiscreteSeries.SignFrame J ε`), that is, an invertible matrix with
`pᴴ J p = diag ε`.
-/

namespace New

open _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {n : Type _} [Fintype n] [DecidableEq n]

variable {ε : n → ℤˣ} {A : ℕ} {J : Matrix n n ℂ}
  {l : HCParam (n := n) ε} [p : SignFrame J ε] [IsHermitianInvolution J]

/-- The isomorphism g ↦ P⁻¹gP from U(J) to U(diag ε), for the matrix P of a frame, carries the
measure `New.haarU` of U(J), which is the `volume` there, to that of U(diag ε). -/
lemma DiscreteSeries.measurePreserving_frameEquiv : MeasurePreserving (frameEquiv (p := p)) :=
  -- the bijection is g ↦ p⁻¹ g p by definition, and it scales the form by 1
  measurePreserving_haarU p.matrix⁻¹ p.matrix 1 _ (by simp [p.gram_eq]) (fun _ ↦ rfl)

/-- The integral over U(J) of f(p⁻¹gp), for the frame p, is the integral of f over U(diag ε). -/
theorem DiscreteSeries.integral_comp_frameEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : USign ε → E) : ∫ g : U J, f (frameEquiv g) = ∫ g : USign ε, f g :=
  measurePreserving_frameEquiv.integral_comp frameEquiv.measurableEmbedding _

/-- If l = 2λ is a parameter with gap 500n³+A, J is a hermitian involution and pᴴJp = diag(ε), the
function deg_λ c_λ (formal degree times coefficient), carried to U(J) by the frame p, is an
idempotent kernel on U(J): continuous, integrable, self-adjoint, nonzero at 1 and reproducing
under convolution. -/
theorem isIdempotentKernel_dsCoeffInFrame [Nonempty n] (hl_gap : l.HasLargeGap A) :
    IsIdempotentKernel fun g : U J ↦ l.formalDegree * l.dsCoeffInFrame g := by
  -- The kernel of `-l` is `l.formalDegree * l.dsCoeff`, the complex conjugate of that of `l`; carry
  -- it over to `U J` along the measure preserving isomorphism `frameEquiv`.
  have h_kernel : IsIdempotentKernel (-l).dsKernel :=
    HCParam.HasLargeGap.isIdempotentKernel_dsKernel hl_gap.neg
  have h_pullback : IsIdempotentKernel fun g : U J ↦ (-l).dsKernel (frameEquiv g) :=
    { continuous := by fun_prop
      integrable := measurePreserving_frameEquiv.integrable_comp_of_integrable h_kernel.integrable
      apply_inv g := by simp [← h_kernel.apply_inv]
      apply_one_ne_zero := by simp [h_kernel.apply_one_ne_zero]
      convolution_eq x y := by simp [← h_kernel.convolution_eq, ← integral_comp_frameEquiv] }
  simpa [dsKernel, HCParam.formalDegree, HCParam.dsCoeffInFrame] using h_pullback

end New

/-! ## Degree of T, invariance under the Bessel subgroups, and T†T -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Localization
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Localizing products of discrete series coefficients near the compact subgroups

This file treats a group `S` with a map `j : S →* U(ε) × U(η)` that satisfies
`New.DiscreteSeries.IsLaplaceDatum`. It proves facts about `New.HCParam.laplaceIntegrand`, the
product of the first discrete series coefficient, the conjugate of the second and `exp (-φ)`. It
shows that a coefficient with a large gap decays away from the maximal compact subgroup. It also
shows that, if `1 ≤ B` and both noncompact parts at `s` are small, the integrand takes the same
value at some `t` for which both components of `j t` are near `1`.

## Main definitions and results

* `New.DiscreteSeries.noncompactPart ε g`: the noncompact part `g - blockDiagPart ε g` of a
  matrix `g`.
* A coefficient with a large gap is small where the noncompact part of its argument is large
  (`New.DiscreteSeries.norm_dsCoeff_pow_four_le`).
* If `1 ≤ B` and both noncompact parts at `s` are small, then `laplaceIntegrand` takes the same
  value at some `t` for which both components of `j t` are near `1`
  (`New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le`).

Notions from other files:
* `New.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `New.blockDiagPart ε g`: the compact part of `g`, which keeps the entries `g i j` with
  `ε i = ε j`.
* `New.HCParam.lowestKType l`, `New.HCParam.dsCoeff l`: the highest weight of the lowest `K`-type
  of the parameter `l`, and the matrix coefficient of that `K`-type.
* `New.DiscreteSeries.IsLaplaceDatum`: the properties of `j` and `φ` that Laplace's method uses.
* `New.HCParam.laplaceIntegrand`: the function to which Laplace's method applies.

## Relation to the literature

This file uses the discrete series coefficient that is known as Flensted-Jensen's function, the
coefficient of the lowest `K`-type of a discrete series
(defined in `Lib.DiscreteSeries.FlenstedJensen.Defs`).
-/

noncomputable section

section Localization

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder _root_.Int _root_.Finset.Int _root_.GRHReadable.New.HCParam

namespace New.DiscreteSeries

open _root_.Matrix.Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {l : HCParam ε} {η : m → ℤˣ} {k : HCParam η}
  {j : S →* USign ε × USign η} {τ : X → m} {B : ℝ} {M : ℕ}

/-! ### The relation `g ε gᴴ = ε` row by row -/

/-! ### The block on `X` -/

/-- If `u` is unitary (`uᴴ * u = 1`) and `f : X ⊕ Y ≃ n` sends `X` to coordinates where `ε` is `1`,
then `u`, extended by `1` on the coordinates from `Y`, is an element `s` of `USign ε`: `s -
1 = inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ`. Here `inclMatrix ℂ (f ∘ .inl)`
is the matrix of the inclusion of `X` in `n`. -/
lemma exists_unitary_sub_one_eq_inclMatrix {u : Matrix X X ℂ} {Y : Type} [Fintype Y]
    (f : X ⊕ Y ≃ n) (hε : ∀ x : X, ε (f (.inl x)) = 1) (hu : uᴴ * u = 1) :
    ∃ s : USign ε, (s : Matrix n n ℂ) - 1 =
      inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ := by
  set Q : Matrix n X ℂ := inclMatrix ℂ (f ∘ .inl) with hQ
  have hQ_iso : Qᴴ * Q = 1 := by ext; simp [hQ, inclMatrix, Matrix.mul_apply, one_apply, eq_comm]
  have hQ_sgn : signMatrix ε * Q = Q := by
    ext i x
    by_cases hi : i = f (.inl x) <;> simp [hQ, inclMatrix, signMatrix, one_apply, hε, hi]
  have hQ_sgn' : Qᴴ * signMatrix ε = Qᴴ := by
    rw [← conjTranspose_signMatrix, ← conjTranspose_mul, hQ_sgn]
  have h_expand : (uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1) = uᴴ * u - 1 := by noncomm_ring
  suffices h_form : (1 + Q * (u - 1) * Qᴴ)ᴴ * signMatrix ε * (1 + Q * (u - 1) * Qᴴ) =
      signMatrix ε from
    ⟨U.of IsHermitianInvolution.isUnit _ h_form, by simp⟩
  calc (1 + Q * (u - 1) * Qᴴ)ᴴ * signMatrix ε * (1 + Q * (u - 1) * Qᴴ)
      = signMatrix ε + Q * (uᴴ - 1) * (Qᴴ * signMatrix ε) + signMatrix ε * Q * (u - 1) * Qᴴ +
          Q * (uᴴ - 1) * (Qᴴ * (signMatrix ε * Q)) * (u - 1) * Qᴴ := by
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_left_comm]
    _ = signMatrix ε + Q * ((uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1)) * Qᴴ := by
        simp [hQ_sgn, hQ_sgn', hQ_iso, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    _ = signMatrix ε := by simp [h_expand, hu]

/-! ### The phases at the logarithms -/

/-! ### Left translation by `U(X)` -/

/-! ### Decay away from the maximal compact subgroup -/

end New.DiscreteSeries

end Localization

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Periods
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lower bounds for periods by Laplace's method

This file proves lower bounds for periods of discrete series coefficients. Let
`j : S →* U(ε) × U(η)` be a homomorphism and write `θ` for the function `laplaceIntegrand` on `S`.
Laplace's method bounds the volume of a large ball by a power of `β` times `‖∫ θ‖`, where `β` bounds
the dimensions and the entries of the parameters.

## Main definitions and results

* The values of `θ` lie in a cone about the positive real axis, up to an exponentially small error
  (`IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add`). With the decay of the coefficients, `θ` is
  integrable and the volume of a large ball is at most a power of `β` times `‖∫ θ‖`
  (`IsLaplaceDatum.laplace_method`). The file `PositionGroup` applies this to the group of a
  stationary position.

Notions from other files:
* `USign ε` is the unitary group `U(ε)` of the diagonal form with signs `ε`, and
  `U.sum (signMatrix_sum ε η)` is the block embedding `(g, g') ↦ g ⊕ g'` of `U(ε) × U(η)`.
* `l.dsCoeff g` is the discrete series coefficient with doubled Harish-Chandra parameter
  `l = 2λ : HCParam ε`, given by Flensted-Jensen's integral and normalised to take the value `1`
  at the identity; `l.lowestKType` is the highest weight of its lowest `K`-type. On the maximal
  compact subgroup it is the coefficient at the highest weight vector of this `K`-type
  (`New.dsCoeff_of_mem_maxCompactU`).
* A parameter `l = 2λ` indexed by `n` has gap `A` if its entries are distinct and congruent to
  `card n - 1` mod 2, and `|λ a - λ b| ≥ A` whenever `ε a ≠ ε b`; `l.HasLargeGap h` says that `l`
  has gap `500 (card n)³ + h`.
* `l.laplaceIntegrand k j φ s` is the coefficient of `l` at the first component of `j s`, times the
  conjugate of the coefficient of `k` at the second, times `exp (-φ s)`.
* `IsLaplaceDatum l k j τ B e φ` collects the hypotheses of Laplace's method. Let `μ`, `μ'` be the
  weights `l.lowestKType`, `k.lowestKType` and let `j s = (g, g')`.
  - The parameter `l` is steep (`IsSteep`) for the splitting `e : X ⊕ Fin M ≃ n`: on `X` the sign is
    `+1` and `μ` is `0`; on the other `M` indices the signs are `+, -, +, …` and `μ` decreases
    strictly in `[-3 B, -B]`.
  - The weight `μ'` is nonnegative, at most `3 B` if `η` takes both signs, and `0` on the image of
    `τ : X → m`, where the sign is `+1`.
  - The phase `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is additive and imaginary, and
    `tr (g - 1) = tr (g' - 1)`.
  - For each unitary `u` indexed by `X` there is an `s` such that `g - 1` and `g' - 1` are `u - 1`
    extended by zero along `e` and along `τ`.

## Relation to the literature

This file is the step of Laplace's method that makes restriction periods explicitly large. Near 1 a
discrete series coefficient of U(p,q) is an explicit phase times a number close to the interval
[0,1], up to a tenth of its size and an exponentially small error, so that the losses at the
archimedean places are at most powers of the weights. The integral formula for coefficients,
non-vanishing of periods and fixed-rank asymptotics for coherent states are known in the literature.
Related work: Nelson–Venkatesh, The orbit method and analysis of automorphic forms, 2021; H. He, On
the Gan–Gross–Prasad conjecture for U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically
induced representations, 2007.
-/

section LaplaceMethod

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Complex _root_.Real _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.GRHReadable.New.HCParam

namespace New.DiscreteSeries

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] [Nonempty n] [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε}
  {k : HCParam η} {τ : X → m} {B β T : ℝ} {L M h : ℕ} {e : X ⊕ Fin M ≃ n}
  {j : S →* USign ε × USign η} {φ : S → ℂ}

open _root_.Matrix.Norms.L2Operator

/-- Integration of the bound `‖f‖ ≤ 2 re f + c G`: if moreover `‖f‖ ≥ 1 / 4` on `A`, then
`ν(A) / 4 ≤ 2 ‖∫ f‖ + c ∫ G`. -/
lemma measureReal_div_four_le {α : Type} [MeasurableSpace α] (ν : Measure α) {f : α → ℂ}
    {G : α → ℝ} {c : ℝ} {A : Set α} (hf : Integrable f ν) (hG : Integrable G ν)
    (h_le : ∀ s : α, ‖f s‖ ≤ 2 * (f s).re + c * G s) (hA : ∀ s ∈ A, 1 / 4 ≤ ‖f s‖) :
    ν.real A / 4 ≤ 2 * ‖∫ s : α, f s ∂ν‖ + c * ∫ s : α, G s ∂ν := by
  have h_re : Integrable (fun s : α ↦ (f s).re) ν := hf.re
  calc ν.real A / 4 ≤ 1 / 4 * ν.real {s : α | 1 / 4 ≤ ‖f s‖} := by
        linarith [(measureReal_mono hA (hf.measure_norm_ge_lt_top (by norm_num)).ne :
          ν.real A ≤ ν.real {s : α | 1 / 4 ≤ ‖f s‖})]
    _ ≤ ∫ s, ‖f s‖ ∂ν :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦ norm_nonneg (f s)) hf.norm (1 / 4)
    _ ≤ ∫ s, 2 * (f s).re + c * G s ∂ν :=
        integral_mono hf.norm ((h_re.const_mul 2).add (hG.const_mul c)) h_le
    _ = 2 * (∫ s, f s ∂ν).re + c * ∫ s, G s ∂ν := by
        rw [integral_add (h_re.const_mul 2) (hG.const_mul c), integral_const_mul,
          integral_const_mul, show ∫ s, (f s).re ∂ν = (∫ s, f s ∂ν).re from integral_re hf]
    _ ≤ 2 * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by linarith [re_le_norm (∫ s, f s ∂ν)]

variable [MeasurableSpace S] [MeasurableMul S] (ν : Measure S) [ν.IsMulRightInvariant]

/-- The covering bound for two radii, for a right invariant measure `ν` on `S` and the `L²` operator
norm: for `J : S →* U(ζ)` with `ζ` indexed by `ι` and `β ≥ 10¹²`, the volume of `{‖J s‖ ≤ β + 1}` is
at most `β ^ (16 (card ι)²)` times that of `{‖J s - 1‖ ≤ (200 β⁵)⁻¹}`. -/
lemma measure_large_ball_le_pow_mul_small_ball {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ζ : ι → ℤˣ} (J : S →* USign ζ) (hβ : 10 ^ 12 ≤ β) :
    ν {s : S | ‖(J s : Matrix ι ι ℂ)‖ ≤ β + 1} ≤ ENNReal.ofReal (β ^ (16 * card ι ^ 2)) *
      ν {s : S | ‖(J s : Matrix ι ι ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹} := by
  have hβ16 : 16 ≤ β := le_trans (by norm_num) hβ
  have h_radii : 3 * (200 * β ^ 5) * (β + 1) ^ 2 ≤ β ^ 8 := by
    field_simp
    nlinarith
  have h_one : 1 ≤ 200 * β ^ 5 := by nlinarith [one_le_pow₀ (n := 5) (by linarith : 1 ≤ β)]
  simpa only [mul_one, ← pow_mul, ← mul_assoc, Nat.reduceMul] using
    measure_ball_le_covering ν J 1 h_one (by linarith) h_radii

end New.DiscreteSeries

end LaplaceMethod
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The measure `F.partialGroupMeasure l i` of the place data `F` is non-zero. It is the convolution
of the measures `heisenbergMeasure a` and `F.floorMeasure a` over the `i` floors l ≤ a < l + i.
Floor a < ϱ is the hyperbolic pair e_a, e*_a, floor ϱ is z, and floor ϱ + 1 holds the other middle
vectors. -/
lemma partialGroupMeasure_ne_zero {F : PlaceData ι T m} : F.partialGroupMeasure l i ≠ 0 := by
  have h_heis (a : ℕ) : (heisenbergMeasure a : Measure T.G) ≠ 0 := by
    obtain ha | ha : a < 𝔰.ϱ ∨ 𝔰.ϱ ≤ a := lt_or_ge a 𝔰.ϱ
    · -- it is a factor of `F.floorMeasure a`
      intro h_zero
      apply F.floorMeasure_ne_zero a
      rw [floorMeasure, ite_eq_left ha, h_zero, mconv_zero]
    · rw [heisenbergMeasure_eq_dirac_one ha]
      exact dirac_ne_zero
  -- the total mass of a convolution is the product of the total masses
  have h_univ (μ μ' : Measure T.G) [SFinite μ] [SFinite μ'] :
      (μ ∗ₘ μ') Set.univ = μ Set.univ * μ' Set.univ := by
    simp [mconv_apply_eq_lintegral .univ]
  rw [← measure_univ_ne_zero]
  induction i generalizing l with
  | zero => simp [descConv]
  | succ i ih =>
    have h_mass : F.partialGroupMeasure l (i + 1) Set.univ = F.partialGroupMeasure (l + 1) i
      Set.univ *
        (heisenbergMeasure (T := T) l Set.univ * F.floorMeasure l Set.univ) := by
      rw [partialGroupMeasure, descConv, h_univ, h_univ]
    rw [h_mass]
    refine mul_ne_zero ih ?_
    simp [h_heis, floorMeasure_ne_zero]

/-- Let the measure `F.groupMeasure` on the unitary group, the convolution over all floors, be a
Haar measure and equal `ρ ∗ ν`, with `ρ` carried by the subgroup `S`, right invariant under `S` and
commuting with the unit mass at `s`. Then left translation by `s` does not change the `ν`-integral
of a measurable `Φ ≥ 0` that is invariant under left translation by `S` (`S.FixesLeft Φ`). -/
lemma lintegral_mul_left_eq_of_factor {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ] {s : T.G}
    {S : Subgroup T.G} {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} [F.groupMeasure.IsHaarMeasure]
    (h_factor : F.groupMeasure = ρ ∗ₘ ν) (hρ_mem : ∀ᵐ y : T.G ∂ρ, y ∈ S)
    (hρ_right : ∀ t ∈ S, ρ ∗ₘ dirac t = ρ) (hs : dirac s ∗ₘ ρ = ρ ∗ₘ dirac s) (hΦ : Measurable Φ)
    (hΦ_inv : S.FixesLeft Φ) :
    ∫⁻ g : T.G, Φ (s * g) ∂ν = lintegral ν Φ := by
  -- Take `f > 0` integrable for `F.groupMeasure`. For any `μ` with `F.groupMeasure = ρ ∗ₘ μ`, the
  -- integral of `Φ` for `μ` is the integral for `F.groupMeasure` of `Φ * f` divided by the
  -- `ρ`-average of `f`, an expression that does not mention `μ`.
  obtain ⟨f, hf_pos, hf, hf_int⟩ : ∃ f : T.G → NNReal,
      (∀ x : T.G, 0 < f x) ∧ Measurable f ∧ ∫⁻ x : T.G, f x ∂F.groupMeasure < ∞ :=
    exists_pos_lintegral_lt_of_sigmaFinite F.groupMeasure top_ne_zero
  let avg (g : T.G) : ℝ≥0∞ := ∫⁻ y : T.G, f (y * g) ∂ρ
  have h_avg (y : T.G) (hy : y ∈ S) (g : T.G) : avg (y * g) = avg g :=
    calc ∫⁻ x : T.G, f (x * (y * g)) ∂ρ
        = ∫⁻ x : T.G, f (x * g) ∂(ρ ∗ₘ dirac y) := by
          rw [lintegral_mconv_dirac]
          simp only [mul_assoc]
      _ = avg g := by rw [hρ_right y hy]
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact F.partialGroupMeasure_ne_zero (h_factor.trans (zero_mconv ν))
  have h_avg_ne (g : T.G) : avg g ≠ 0 := by
    have hf_ne (x : T.G) : f x ≠ 0 := (hf_pos x).ne'
    simpa (disch := fun_prop) [avg, EventuallyEq, hf_ne] using hρ
  have h_formula (μ : Measure T.G) [SFinite μ] (hμ : F.groupMeasure = ρ ∗ₘ μ) :
      ∫⁻ x : T.G, Φ x / avg x * f x ∂F.groupMeasure = lintegral μ Φ := by
    rw [hμ, lintegral_mconv_symm (by fun_prop)] at hf_int ⊢
    have h_avg_lt : ∀ᵐ g : T.G ∂μ, avg g < ∞ := ae_lt_top (by fun_prop) hf_int.ne
    refine lintegral_congr_ae (h_avg_lt.mono fun g hg ↦ ?_)
    calc ∫⁻ y : T.G, Φ (y * g) / avg (y * g) * f (y * g) ∂ρ
        = ∫⁻ y : T.G, Φ g / avg g * f (y * g) ∂ρ :=
          lintegral_congr_ae (hρ_mem.mono fun y hy ↦ by simp only [hΦ_inv y hy g, h_avg y hy])
      _ = Φ g / avg g * avg g := lintegral_const_mul _ (by fun_prop)
      _ = Φ g := ENNReal.div_mul_cancel (h_avg_ne g) hg.ne
  -- the translate of `ν` by `s` is such a measure too, as `F.groupMeasure` is left invariant
  have h_translate : F.groupMeasure = ρ ∗ₘ (dirac s ∗ₘ ν) := by
    rw [← mconv_assoc, ← hs, mconv_assoc, ← h_factor, dirac_mconv, map_mul_left_eq_self]
  rw [← lintegral_dirac_mconv, ← h_formula _ h_translate, h_formula ν h_factor]

/-- Let `F.groupMeasure`, the convolution of the measures `heisenbergMeasure a` and
`F.floorMeasure a` over all ϱ + 2 floors a (ϱ = `𝔰.ϱ`), be a Haar measure. Let j ≤ ϱ + 2 and let `p`
be a sequence of units. Let w be the inverse of the Weyl element `weylElem j p`, which sends e_a to
p_a e*_a and e*_a to e_a / p̄_a for a < j and fixes the other basis vectors. If Φ ≥ 0 is measurable
and left invariant under G^(j) = `floorGroup j`, the isometries fixing the basis vectors of floor
below j, then Φ(w g) and Φ(g) have the same integral for the convolution `F.partialGroupMeasure 0 j`
over the floors below j. -/
lemma lintegral_partialGroupMeasure_weylElem_inv_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m}
    [F.groupMeasure.IsHaarMeasure] (p : ℕ → Aˣ) (hΦ : Measurable Φ)
    (hΦ_inv : (floorGroup j).FixesLeft Φ) (hj : j ≤ 𝔰.ϱ + 2 := by lia) :
    ∫⁻ g : T.G, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j =
      ∫⁻ g : T.G, Φ g ∂F.partialGroupMeasure 0 j := by
  -- Apply `lintegral_mul_left_eq_of_factor` to the floors `j, …, ϱ + 1` of `F.groupMeasure`; they
  -- are carried by `floorGroup j`, which commutes with `weylElem j p`.
  obtain ⟨i, hij⟩ : ∃ i : ℕ, 𝔰.ϱ + 2 = j + i := Nat.exists_eq_add_of_le hj
  have hM : F.groupMeasure = F.partialGroupMeasure j i ∗ₘ F.partialGroupMeasure 0 j := by
    rw [groupMeasure, hij, partialGroupMeasure, descConv_add, zero_add]
  have h_comm : F.partialGroupMeasure j i ∗ₘ dirac (weylElem j p)⁻¹ =
      dirac (weylElem j p)⁻¹ ∗ₘ F.partialGroupMeasure j i := by
    refine mconv_comm_of_ae (ae_partialGroupMeasure_mem.mono fun s hs ↦ ?_)
    have h_commute : (weylElem j p : T.G)⁻¹ * s = s * (weylElem j p)⁻¹ :=
      (commute_weylElem hs).inv_left.eq
    rw [dirac_mconv_dirac, dirac_mconv_dirac, h_commute]
  have h_right (t : T.G) (ht : t ∈ floorGroup j) :
      F.partialGroupMeasure j i ∗ₘ dirac t = F.partialGroupMeasure j i :=
    partialGroupMeasure_mconv_dirac hij.symm ht
  exact lintegral_mul_left_eq_of_factor hM ae_partialGroupMeasure_mem h_right h_comm.symm hΦ hΦ_inv

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Depth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x : T.G} (a : Fin 𝔰.ϱ) {p : ℕ → Aˣ}

/-- Deep vectors are rare. For x in the set `F.positions` and every g, take the s-th power of the
depth of e_a at σ g and σ g x. Integrate it for the measure `F.floorMeasure a` in σ, over the σ with
σ g near at a + 1. The integral is at most Λ^(10⁴ n) (`F.FloorMassLe`), where Λ = `Γ.loss` is the
constant of the gauge and n = `𝔰.n`. -/
lemma floorMassLe_depth_pow (hx : x ∈ F.positions) :
    F.FloorMassLe a (Γ.loss ^ (10 ^ 4 * 𝔰.n)) fun g : T.G ↦ F.depth a g x ^ F.volumeExponent := by
  -- For `g` in the box `F.boxSet` the depth at `σ * g` is at most `φ(y_X)`, where `y = σ⁻¹ e_a`.
  refine Γ.floorMassLe_of_chart (b := a.castSucc) (fun ξ hξ g ↦ ?_) fun g hg ↦ ?_
  · simp only [depth_mul_left hξ]
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g x 0) φ := Γ.exists_commonBound g hg x hx 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (σ : T.G) (hσ : σ ∈ floorGroup a) :
      F.depth a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) :=
    hφ.depth_le fun w _ ↦ (isOrthogonalBelow_orthonormalPart_mulVec w).mulVec
      (mem_partialUnitriangularGroup_of_mem_floorGroup hσ) le_rfl
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ :=
    fun v ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ v) ^ F.volumeExponent
  -- The bound over size `7` on the quadric comes from the bound over size `7 + 4` on X', at the
  -- cost of a factor `Λ ^ (99 n (7 + 6))`.
  have h_free : ∫⁻ u in Γ.vecsOfSize 11, φ u ^ F.volumeExponent ≤ Γ.loss ^ (99 * 𝔰.n * 12) :=
    hφ.lintegral_le 11
  have h_quadric : ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure a.castSucc ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) :=
    calc
      _ ≤ Γ.loss ^ (99 * 𝔰.n * 13) * Γ.loss ^ (99 * 𝔰.n * 12) :=
        setLIntegral_orthonormalPart_le (j := 7) (hρ := .inr rfl) h_free
      _ = Γ.loss ^ (99 * 𝔰.n * 13 + 99 * 𝔰.n * 12) := by rw [pow_add]
      _ ≤ Γ.loss ^ (10 ^ 4 * 𝔰.n) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
  exact ⟨Ψ, h_quadric, by fun_prop, fun σ hσ ↦ pow_le_pow_left' (h_depth σ hσ) _⟩

end New.Floors.Gauge
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The number 𝖥_j(x; ω): at the position x, the integral against 𝗆_j = `F.partialGroupMeasure 0 j`
of the modulus of the double integral `New.Floors.PlaceData.formIntegrand` that defines
`F.floorForm`. -/
def PlaceData.formIntegrandL1Norm (ω : T.G → ℂ) : ℝ≥0∞ :=
  ∫⁻ g : T.G, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.partialGroupMeasure 0 j

end

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.OneFrame
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace IsPairingKernel

/-! ### Weighted squares and their sums over the floors -/

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
with `d` commuting with `floorGroup j`. Consider the weighted square `F.weightedSquare j k x`. It is
left invariant under R^(j+1) = `partialUnitriangularGroup (j + 1)`. It vanishes at the points g that
are not near at `j + 1`. -/
lemma fixesLeft_weightedSquare_and_eq_zero (hk : F.IsPairingKernel j k d) :
    (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
    ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 := by
  refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
  · -- Write `s = γ ν`: weight and kernel are invariant under `γ`; `ν` fixes the weight and
    -- multiplies the kernel by a character value, of modulus one.
    have hs_low : s ∈ partialUnitriangularGroup j := partialUnitriangularGroup_anti le_self_add hs
    obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν :=
      exists_floorGroup_mul_unipotentBelow hs_low
    have hγ_up : γ ∈ partialUnitriangularGroup (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hs
    have h_weight : F.depthWeight j (γ * ν * g) x = F.depthWeight j g x := by simp [hs_low]
    have h_norm : ‖F.partialCorrelation (j + 1) k (γ * (ν * g)) (γ * (ν * (g * x)))‖ₑ =
        ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ := by
      rw [hk.partialCorrelation_mul_left j.le_succ ⟨hγ_up, hγ⟩, hk.equivariance hν hν]
      simp [← ofReal_norm]
    rw [weightedSquare, weightedSquare, h_weight, ← h_norm]
    simp only [mul_assoc]
  · have h_zero : F.partialCorrelation (j + 1) k g (g * x) = 0 :=
      not_imp_comm.1 hk.isNear_of_partialCorrelation_ne_zero hg
    simp [h_zero]

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
`d` commuting with `floorGroup j`. The sum 𝖻_j = `F.weightedSquareSum k x j` of the integrated
weighted squares of `k` over the floors from `j` on is left invariant under
R^(j) = `partialUnitriangularGroup j` and vanishes at the points g that are not near at `j`. -/
lemma fixesLeft_weightedSquareSum_and_eq_zero (hk : F.IsPairingKernel j k d) (x : T.G) :
    (partialUnitriangularGroup j).FixesLeft (F.weightedSquareSum k x j) ∧
    ∀ g : T.G, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by
  -- Descending induction on the floor `j`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the point `g = 1`, which the statement does
  -- not mention: it only fills the argument, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k x j 1 with
  | case2 j _ hj => simp [weightedSquareSum.eq_1 _ _ _ j, hj]
  | case1 j _ hj ih =>
    obtain ⟨h_sum_inv, h_sum_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquareSum k x (j + 1)) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquareSum k x (j + 1) g = 0 :=
      ih 1 (hk.mono j.le_succ)
    obtain ⟨h_square_inv, h_square_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 :=
      hk.fixesLeft_weightedSquare_and_eq_zero
    simp only [Subgroup.FixesLeft, weightedSquareSum.eq_1 _ _ _ j, hj, ite_true]
    refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
    · -- The integrand is invariant under `partialUnitriangularGroup (j + 1)`, so
      -- `lintegral_floorMeasure_mul_right` absorbs `s`.
      have h_inv :
          (partialUnitriangularGroup (j + 1) ⊓ ⊤).FixesLeft fun σ : T.G ↦
            F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) :=
        fun s ⟨hs, _⟩ σ ↦ by simp only [mul_assoc, h_square_inv s hs, h_sum_inv s hs]
      simpa only [mul_assoc] using lintegral_floorMeasure_mul_right le_top h_inv ⟨hs, ⟨⟩⟩
    · -- For `σ` in `floorGroup j` the point `σ g` is not near at `j + 1`, so the integrand
      -- vanishes.
      by_contra h_ne
      obtain ⟨σ, hσ, h_integrand⟩ : ∃ σ ∈ floorGroup j,
          F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) ≠ 0 :=
        exists_ne_zero_of_ae F.ae_floorMeasure_mem h_ne
      have h_far : ¬F.IsNear (j + 1) (σ * g) := fun h_near ↦ hg (h_near.of_floorGroup_mul hσ)
      exact h_integrand (by rw [h_square_far _ h_far, h_sum_far _ h_far, add_zero])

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

/-- Deep vectors are rare, one floor. Let `Γ` be a gauge for the data `F` of a place, with constant
Λ = `Γ.loss`, let n = `𝔰.n` = ϱ + 1 be the number of floors, each with its measure
`F.floorMeasure a`, and let `x` lie in `F.positions`. The inverse depth weight
`F.invDepthWeight (a + 1) x` at `σ g` has integral over the `σ` of floor `a` at most Λ^(10⁴ n) times
the inverse depth weight of length `a` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_floorMeasure_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    (a : Fin 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (a + 1) x (σ * g) ∂F.floorMeasure a ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) * F.invDepthWeight a x g := by
  -- On floor `a` the integrand is `F.invDepthWeight a x g` times the power of the depth, cut to the
  -- near points.
  have h_set : MeasurableSet {σ : T.G | F.IsNear (a + 1) (σ * g)} :=
    measurable_mul_const g measurableSet_isNear
  have h_eq : ∀ σ ∈ floorGroup a.val, F.invDepthWeight (a + 1) x (σ * g) =
      {σ : T.G | F.IsNear (a + 1) (σ * g)}.indicator
        (fun σ : T.G ↦ F.depth a (σ * g) x ^ F.volumeExponent * F.invDepthWeight a x g) σ := by
    intro σ hσ
    by_cases h_near : F.IsNear (a + 1) (σ * g)
    · simp [invDepthWeight, h_near, h_near.of_floorGroup_mul hσ, depthWeight_succ, ENNReal.mul_inv,
        mem_partialUnitriangularGroup_of_mem_floorGroup hσ, depth_ne_zero, depth_ne_top,
          ENNReal.inv_pow,
        mul_comm]
    · simp [invDepthWeight, h_near]
  rw [lintegral_floorMeasure_congr rfl h_eq, lintegral_indicator h_set,
    lintegral_mul_const _ (by fun_prop)]
  grw [Γ.floorMassLe_depth_pow a hx g]

/-- Deep vectors are rare, several floors. Let `Γ` be a gauge for the place datum `F`, with constant
Λ = `Γ.loss`, let n = `𝔰.n` and `l + i ≤ ϱ`, and let `x` lie in `F.positions`. The inverse depth
weight of length `l + i` at `σ g` has integral over the `σ` in the `i` floors from `l` on at most
Λ^(10⁴ n i) times the inverse depth weight of length `l` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_descConv_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (l + i) x (σ * g) ∂descConv F.floorMeasure l i ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ i * F.invDepthWeight l x g := by
  induction i generalizing l g with
  | zero => simp [descConv]
  | succ i ih =>
    let C : ℝ≥0∞ := Γ.loss ^ (10 ^ 4 * 𝔰.n)
    -- Integrate over floor `l` last, and apply the bound for the floors from `l + 1` on.
    calc ∫⁻ σ, F.invDepthWeight (l + (i + 1)) x (σ * g) ∂descConv F.floorMeasure l (i + 1)
        = ∫⁻ τ, ∫⁻ σ, F.invDepthWeight (l + 1 + i) x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) i ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, C ^ i * F.invDepthWeight (l + 1) x (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ C ^ i * (C * F.invDepthWeight l x g) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          grw [Γ.lintegral_invDepthWeight_floorMeasure_le hx ⟨l, by lia⟩]
      _ = C ^ (i + 1) * F.invDepthWeight l x g := by rw [pow_succ, mul_assoc]

/-! ### The bound for one frame -/

/-- All floors above `l`. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ + 1`. The Haar
measure `F.groupMeasure` factors as the convolution of `ascConv heisenbergMeasure l`, the measure of
the unipotent group of the first `l` floors, with an s-finite measure `ρ`; and the integral of the
cut square against `ρ` and the floors up to `l`, times the costs of the floors below `l`, is at most
the product of all costs times the squared L² norm of the kernel.

The factorization is a form of Weil's quotient integral formula for the unipotent group of the
first `l` floors, with an s-finite measure `ρ` on the group in place of the invariant measure on
cosets. -/
lemma Gauge.exists_factor_cutSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ + 1) :
    ∃ ρ : Measure T.G, SFinite ρ ∧
      F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ ρ ∧
      (∏ a ∈ range l, Γ.climbConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, Γ.cutSquare k l g y ∂ρ ∂descConv F.floorMeasure 0 (l + 1) ≤
        (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom
            0 := by
  have h_meas (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  induction hl using Nat.decreasingInduction with
  | self =>
    refine ⟨F.quotientMeasureFrom 0, inferInstance, by
      simp [partialGroupMeasure_zero_eq, ascConv], ?_⟩
    -- Above the top floor the kernel is not averaged and there is no cost.
    gcongr ?_ * ∫⁻ g, ∫⁻ y, ?_ ∂_ ∂_
    · simp [climbConst, prod_range, Fin.prod_univ_castSucc]
    · simp [cutSquare, partialCorrelation, descConv]
  | of_succ l hl ih =>
    -- By induction there is such a measure `ρ` for `l + 1`.
    obtain ⟨ρ, hρ, h_factor_succ, h_mass⟩ := ih (by lia)
    have h_factor : F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ (heisenbergMeasure l ∗ₘ ρ) := by
      rw [h_factor_succ, ascConv, mconv_assoc]
    refine ⟨heisenbergMeasure l ∗ₘ ρ, inferInstance, h_factor, le_trans ?_ h_mass⟩
    grw [prod_range_succ, mul_assoc, descConv_succ (l + 1), lintegral_mconv_symm (by fun_prop),
      ← lintegral_const_mul (Γ.climbConst l) (by fun_prop)]
    gcongr with g
    -- `Γ.cutSquare k (l + 1) g'` is left invariant under `unipotentBelow (l + 1)`, so
    -- `lintegral_mul_left_eq_of_factor` lets `y` move by `σ`.
    have h_shift (σ : T.G) (hσ : σ ∈ floorGroup (l + 1)) :
        ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ =
          ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ := by
      refine lintegral_mul_left_eq_of_factor h_factor_succ ae_ascConv_mem_unipotentBelow
        (fun ν hν ↦ (ascConv_heisenbergMeasure_invariant hν).1)
        (ascConv_heisenbergMeasure_dirac_comm _ hσ) (by fun_prop) fun ν hν y ↦ ?_
      have h_closeMass :
          Γ.closeMass (l + 1) (σ * g) (ν * y) = Γ.closeMass (l + 1) (σ * g) y := by
        simpa using Γ.closeMass_mul_mul (σ := 1) (g := σ * g) (y := y)
          (by simp [ascConv_heisenbergMeasure_invariant hν])
      simp [cutSquare, h_closeMass, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν]
    -- Apply `lintegral_cutSquare_le` for each `y`, swap the integrals and undo the shift.
    calc ∫⁻ y, Γ.cutSquare k l g y ∂heisenbergMeasure l ∗ₘ ρ
        = ∫⁻ y, ∫⁻ n, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ∂ρ :=
          lintegral_mconv_symm (by fun_prop)
      _ ≤ ∫⁻ y, Γ.climbConst l *
            ∫⁻ σ, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) ∂ρ :=
          lintegral_mono fun y ↦ Γ.lintegral_cutSquare_le hK hjl hl.le_pred g y
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_floorMeasure_congr rfl h_shift]

/-- One frame, one pivot. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ`. Over the
position ball `Γ.positionsOfSize`, the squared modulus of the correlation above floor `l`, weighted
by `F.depthWeight l`, has integral at most the product of the costs `Γ.floorConst` of the floors
times the squared L² norm of the kernel. -/
theorem Gauge.lintegral_weightedSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, ∫⁻ g : T.G, F.weightedSquare l k x g
        ∂descConv F.floorMeasure 0 (l + 1) ∂F.groupMeasure ≤
      (∏ a ∈ range 𝔰.ϱ, Γ.floorConst a) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0 := by
  -- Put `x = g⁻¹ ν y` with `ν` in the unipotent group of the first `l` floors. The modulus of the
  -- correlation does not depend on `ν`, and the weight has bounded integral over `ν`.
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  have h_meas : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  obtain ⟨ρ, hρ, h_factor, h_mass⟩ := Γ.exists_factor_cutSquare_le hK hjl hl.step
  grw [← h_mass, lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  gcongr with g
  suffices h_inner : ∀ y : T.G,
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.weightedSquare l k · g) (g⁻¹ * (ν * y))
          ∂ascConv heisenbergMeasure l ≤
        (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y by
    rw [← lintegral_indicator h_positions, ← lintegral_mul_left_eq_self _ g⁻¹, h_factor,
      lintegral_mconv_symm (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_mono h_inner
  intro y
  have h_bound : (∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight l g) (g⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure l) * ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2 ≤
      (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y := by
    by_cases h_up : F.partialCorrelation (l + 1) k g y = 0
    · simp [h_up]
    by_cases h_closeMass : Γ.closeMass l g y = 0
    · -- Almost no `ν` has `g⁻¹ ν y` in `Γ.positionsOfSize`, so the integral of the weight vanishes.
      rw [lintegral_congr_of_ae_imp ((lintegral_eq_zero_iff (by fun_prop)).1 h_closeMass)
        (g := fun _ ↦ 0) (by simp +contextual)]
      simp
    · have h_near : F.IsNear l g := (hK.isNear_of_partialCorrelation_ne_zero h_up).anti l.le_succ
      rw [cutSquare, top_mul h_closeMass, top_inf_eq]
      grw [Γ.lintegral_depthWeight_le hl g y h_near]
      gcongr with a ha
      have ha_lt : a < 𝔰.ϱ := (mem_range.1 ha).trans_le hl
      rw [climbConst, ite_eq_left ha_lt]
  refine le_of_eq_of_le ?_ h_bound
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
  simp [weightedSquare, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν, Set.indicator]

/-- **One frame.** Let `k` be a pairing kernel at floor `j ≤ ϱ`. Over the position ball
`Γ.positionsOfSize`, the integral of `F.weightedSquareIntegral j k` for `F.groupMeasure` is at most
`𝔰.n` = ϱ + 1 times the product of the costs `Γ.floorConst l`, l < ϱ, times the squared L² norm of
`k` for `F.quotientMeasureFrom 0` in each variable. -/
theorem Gauge.lintegral_weightedSquareIntegral_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, F.weightedSquareIntegral j k x ∂F.groupMeasure ≤
      𝔰.n * ((∏ l ∈ range 𝔰.ϱ, Γ.floorConst l) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0) :=
  lintegral_weightedSquareIntegral_le_of_lintegral_le hK hj fun hjl hl ↦
    Γ.lintegral_weightedSquare_le hK hjl hl

/-- Let `W` be a cut Bessel function, j ≤ ϱ, 𝖬 = `F.groupMeasure` a Haar measure, `p` any sequence
of units, `q` a head of length `j` for the gauge `Γ`, and `S` a subset of the position ball of the
gauge `Γ'`. Let `f` have the gain `e` on `S`: f(x)² is at most e² times
`Γ.weightedSquareProduct j p q W x`, the product of the two second moments at x with its constants.
Then `F.headDensity j p q` times ∫_S f d𝖬 is at most e times the squared norm `F.pairingNormSq W` of
the correlation, times the product over l < ϱ of the `F.floorModulus l`,
`P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)`, Λ^(1500000 n³ + 1) and Λ'^(25000 n²), where
Λ = `Γ.loss`, Λ' = `Γ'.loss` and n = ϱ + 1. -/
theorem Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq {p q : ℕ → Aˣ} {I : Type} [Fintype I]
    {W : T.G → EuclideanSpace ℂ I} (Γ Γ' : Gauge F) (hW_cut : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    [F.groupMeasure.IsHaarMeasure] (hq : Γ.IsHead j q) {S : Set T.G} {e : ℝ≥0∞} {f : T.G → ℝ≥0∞}
    (hS : S ⊆ Γ'.positionsOfSize)
    (h_point : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x : T.G in S, f x ∂F.groupMeasure ≤
      e * (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) *
        Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ'.loss ^ (25000 * 𝔰.n ^ 2) * F.pairingNormSq W *
          Γ.loss := by
  -- Square both sides. Cauchy–Schwarz splits the integral into two integrals of
  -- `weightedSquareIntegral`, which `Gauge.lintegral_weightedSquareIntegral_le` bounds by
  -- `pairingNormSq W`, the second up to the modulus `J` of left translation by `weylRatio j p q`.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2
  let J : ℝ≥0∞ := ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))
  let V : ℝ≥0∞ := ∏ l ∈ range 𝔰.ϱ, Γ'.floorConst l
  have h_mod : F.headDensity j p q ^ 2 * D * J ≤ Γ.loss ^ 2 :=
    (F.headDensity_sq_mul_eq_modulus p q hj).trans_le
      (Γ.modulus_le 2 _ (Γ.mem_ofSize_mono (hq j le_rfl)))
  have ker₁ : F.IsPairingKernel 0 (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW_cut 0
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hW_cut j p q
  have hW_meas : StronglyMeasurable W := hW_cut.stronglyMeasurable
  let N₁ : T.G → ℝ≥0∞ := F.weightedSquareIntegral 0 (frameCorrelation W 1)
  let N₂ : T.G → ℝ≥0∞ := F.weightedSquareIntegral j (frameCorrelation W (weylRatio j p q))
  let E₁ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₁ x ∂F.groupMeasure
  let E₂ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₂ x ∂F.groupMeasure
  have h_cs : (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2 ≤
      e ^ 2 * (D * Γ.floorsConst ^ 3 * E₁) * E₂ := by
    -- Bound `f`, which need not be measurable, by a square root; then enlarge `S`.
    let u : T.G → ℝ≥0∞ := fun x ↦ (e ^ 2 * Γ.weightedSquareProduct j p q W x) ^ (2⁻¹ : ℝ)
    have hu_meas : Measurable u := by fun_prop [weightedSquareProduct, weightedSquareIntegral]
    have hN₁ : Measurable N₁ := by fun_prop [weightedSquareIntegral]
    have hN₂ : Measurable N₂ := by fun_prop [weightedSquareIntegral]
    have hf_le (x : T.G) (hx : x ∈ S) : f x ≤ u x :=
      (le_rpow_inv_iff two_pos).2 (mod_cast h_point x hx)
    have hu_sq (x : T.G) : u x ^ 2 ≤ e ^ 2 * (D * Γ.floorsConst ^ 3 * N₁ x) * N₂ x :=
      (rpow_inv_natCast_pow two_ne_zero _).trans_le
        (by rw [weightedSquareProduct, mul_assoc (e ^ 2)])
    calc (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
        ≤ (∫⁻ x in Γ'.positionsOfSize, u x ∂F.groupMeasure) ^ 2 := by
          grw [setLIntegral_mono hu_meas hf_le, lintegral_mono_set hS]
      _ ≤ (∫⁻ x in Γ'.positionsOfSize, e ^ 2 * (D * Γ.floorsConst ^ 3 * N₁ x) ∂F.groupMeasure) *
            E₂ :=
          sq_lintegral_le (by fun_prop) (by fun_prop) hu_sq
      _ = e ^ 2 * (D * Γ.floorsConst ^ 3 * E₁) * E₂ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ hN₁]
  have hE₁ : E₁ ≤ 𝔰.n * (V * F.pairingNormSq W) := by
    simpa only [V, PlaceData.pairingNormSq, frameCorrelation, one_mul] using
      Γ'.lintegral_weightedSquareIntegral_le ker₁ zero_le
  have hE₂ : E₂ ≤ 𝔰.n * (V * (J * F.pairingNormSq W)) := by
    -- Left translation by `weylRatio j p q` multiplies the inner integral by `J`.
    have h_translate (g : T.G) :
        ∫⁻ y, ‖⟪W g, W (weylRatio j p q * y)⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
          J * ∫⁻ y, ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 :=
      lintegral_weylRatio_mul (Φ := fun y ↦ ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2) hj (by fun_prop)
    rw [PlaceData.pairingNormSq, ← lintegral_const_mul J (by fun_prop),
      ← lintegral_congr h_translate]
    exact Γ'.lintegral_weightedSquareIntegral_le ker₂ hj
  have h_rank : (𝔰.n : ℝ≥0∞) ≤ Γ'.loss ^ 𝔰.n := by
    grw [← Γ'.two_le_loss]
    exact_mod_cast 𝔰.n.lt_two_pow_self.le
  let C : ℝ≥0∞ :=
    (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)
  have h_floors : Γ'.loss ^ 𝔰.n * V ≤ C * Γ'.loss ^ (25000 * 𝔰.n ^ 2) := by
    have h_exp : 𝔰.n + 4900 * 𝔰.n * 𝔰.ϱ ≤ 25000 * 𝔰.n ^ 2 := by nlinarith
    grw [← pow_le_pow_right₀ Γ'.one_le_loss h_exp]
    simp only [C, V, prod_mul_distrib, prod_const, card_range, ← pow_mul, pow_add]
    exact le_of_eq (by ring)
  -- It remains to collect the constants; `h_rank` and `h_floors` bound those that come from `Γ'`.
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow]
  calc F.headDensity j p q ^ 2 * (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
      ≤ F.headDensity j p q ^ 2 *
          (e ^ 2 * (D * Γ.floorsConst ^ 3 * (𝔰.n * (V * F.pairingNormSq W))) *
            (𝔰.n * (V * (J * F.pairingNormSq W)))) := by grw [h_cs, hE₁, hE₂]
    _ = F.headDensity j p q ^ 2 * D * J * e ^ 2 * Γ.floorsConst ^ 3 * (𝔰.n * V) ^ 2 *
          F.pairingNormSq W ^ 2 := by ring
    _ ≤ Γ.loss ^ 2 * e ^ 2 * Γ.floorsConst ^ 3 * (C * Γ'.loss ^ (25000 * 𝔰.n ^ 2)) ^ 2 *
          F.pairingNormSq W ^ 2 := by grw [h_mod, h_rank, h_floors]
    _ = _ := by
      simp only [C, floorsConst]
      ring

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- **Separating the frames.** Let `p` be a head of length j ≤ ϱ with Weyl element
w_p = `weylElem j p`, let `x` be a position and `F.groupMeasure` a Haar measure. Let `B`, `B'` be
measurable, left invariant under `partialUnitriangularGroup j` and zero off the points near at `j`.
Suppose `f(g)² ≤ K · B(g) / wgt(g) · B'(w_p⁻¹ g) / wgt(w_p⁻¹ g)` where `f(g) ≠ 0`, for the weight
`wgt = F.depthWeight j · x`. Then the square of the integral of `f` against
`F.partialGroupMeasure 0 j` is at most `K · D² · ∫ B · ∫ B'`, with `B`, `B'` integrated against the
convolution of the measures of the floors below `j`. Here `D` is the product of the
`F.floorModulus a (p a)⁻¹` over a < j, times `Γ.floorsConst`. -/
theorem Gauge.sq_lintegral_le_mul_lintegral (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {f B B' : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hB : (partialUnitriangularGroup j).FixesLeft B ∧ ∀ g : T.G, ¬F.IsNear j g → B g = 0)
    (hB' : (partialUnitriangularGroup j).FixesLeft B' ∧ ∀ g : T.G, ¬F.IsNear j g → B' g = 0)
    (hB_meas : Measurable B) (hB'_meas : Measurable B')
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * (B g / F.depthWeight j g x) *
      (B' ((weylElem j p)⁻¹ * g) / F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤
      K * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
        (∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 j) *
        ∫⁻ g : T.G, B' g ∂descConv F.floorMeasure 0 j := by
  -- Cauchy–Schwarz with the weights crossed: `B` at `g` is paired with the inverse weight at
  -- `w_p⁻¹ g`, and conversely. Then integrate each inverse weight over the unipotent group.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst
  have h_weight {Φ : T.G → ℝ≥0∞} (hΦ : ∀ g : T.G, ¬F.IsNear j g → Φ g = 0) (g : T.G) :
      Φ g / F.depthWeight j g x = Φ g * F.invDepthWeight j x g := by
    by_cases h_near : F.IsNear j g
    · simp [invDepthWeight, h_near, div_eq_mul_inv]
    · simp [hΦ g h_near]
  have h_cross (g : T.G) : f g ^ 2 ≤ B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g *
      (K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g))) := by
    by_cases h_zero : f g = 0
    · simp [h_zero]
    refine (hf g h_zero).trans_eq ?_
    rw [h_weight hB.2, h_weight hB'.2]
    ring
  -- In the first integral put `w_p g` for `g`.
  have h_first : ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
    let Φ (g : T.G) : ℝ≥0∞ := B' g * F.invDepthWeight j x (weylElem j p * g)
    have hΦ_inv : (floorGroup j).FixesLeft Φ := by
      simp +contextual [Φ, weylElem_mul_left_comm, hB'.1]
    calc ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
        = ∫⁻ g, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j := by simp [Φ]
      _ = ∫⁻ g, Φ g ∂F.partialGroupMeasure 0 j :=
          lintegral_partialGroupMeasure_weylElem_inv_mul p (by fun_prop) hΦ_inv
      _ ≤ D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
          rw [partialGroupMeasure_zero_eq]
          exact Γ.lintegral_mul_invDepthWeight_le hj hp hx .refl hB' hB'_meas
  -- In the second, `w_p⁻¹` is the Weyl element of the head `star p`.
  have h_second : ∫⁻ g, B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j := by
    grw [← weylElem_star, partialGroupMeasure_zero_eq,
      Γ.lintegral_mul_invDepthWeight_le hj hp.star_head hx .refl hB hB_meas]
    simp [D, floorModulus]
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ (∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j) *
          ∫⁻ g, K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g)) ∂F.partialGroupMeasure 0
            j :=
        sq_lintegral_le (by fun_prop) (by fun_prop) h_cross
    _ ≤ (D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j) *
          (K * (D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j)) := by
        grw [lintegral_const_mul _ (by fun_prop), h_first, h_second]
    _ = _ := by ring

/-- The separation of the frames for the weighted squares of the two correlations ⟨W g, W y⟩ and ⟨W
g, W (w_q⁻¹ w_p y)⟩. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `x` a position
and `F.groupMeasure` a Haar measure. Suppose that, where `f(g) ≠ 0`, the square f(g)² is at most
`K * Γ.floorsConst` times the two sums of weighted squares, at g and at w_p⁻¹ g, each divided by its
weight. Then the square of the integral of `f` against `F.partialGroupMeasure 0 j` is at most `K`
times `Γ.weightedSquareProduct j p q W x`, the product of the second moments
`F.weightedSquareIntegral` of the two correlations and of a constant that depends on `Γ` and `p`. -/
theorem Gauge.sq_lintegral_le_weightedSquareProduct (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure]
    {f : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * Γ.floorsConst *
      (F.weightedSquareSum (frameCorrelation W 1) x j g / F.depthWeight j g x) *
      (F.weightedSquareSum (frameCorrelation W (weylRatio j p q)) x j ((weylElem j p)⁻¹ * g) /
        F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤ K * Γ.weightedSquareProduct j p q W x := by
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio j p q)
  have ker₁ : F.IsPairingKernel j k₁ 1 := Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j k₂ (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  have h_norm : F.weightedSquareIntegral j k₁ x ≤ F.weightedSquareIntegral 0 k₁ x :=
    ker₁.weightedSquareIntegral_le_weightedSquareIntegral_zero hj.step
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ K * Γ.floorsConst * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
          F.weightedSquareIntegral j k₁ x * F.weightedSquareIntegral j k₂ x :=
        Γ.sq_lintegral_le_mul_lintegral hj hp hx (ker₁.fixesLeft_weightedSquareSum_and_eq_zero x)
          (ker₂.fixesLeft_weightedSquareSum_and_eq_zero x) (by fun_prop) (by fun_prop) hf
    _ ≤ K * Γ.weightedSquareProduct j p q W x := by
        grw [h_norm, weightedSquareProduct]
        exact le_of_eq (by ring)

/-- **The cut at the first deep vector.** Let `k` be a pairing kernel (`F.IsPairingKernel`), and
suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has
depth at least `D` at `σ g`. Then `F.pivotL1Norm l k g (g * x)`, the integral over floor `l` of the
modulus of the correlation from floor `l + 1` on, is at most a sum of pieces, one for each floor `a`
with `l ≤ a < ϱ`: the integral of `F.deepModulus x D k a` over the floors from `l` to `a`. -/
theorem PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus {k : T.G → T.G → ℂ} {d g : T.G}
    {D : ℝ≥0∞} {l : ℕ} (hK : F.IsPairingKernel j k d)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
      ∫⁻ σ : T.G, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) := by
  -- Downward induction on `l`: a frame is deep on floor `l`, or its first deep vector comes later.
  induction h_gap : 𝔰.ϱ - l generalizing l g with
  | zero =>
    -- No floor `a` has `l ≤ a`, so the kernel vanishes along the orbit.
    have h_vanish : ¬∃ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 := by
      rintro ⟨σ, hσ, h_ne⟩
      obtain ⟨a, hla, -⟩ : ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x := h_deep σ hσ h_ne
      lia
    have h_zero : F.pivotL1Norm l k g (g * x) = 0 := by
      by_contra h_ne
      exact h_vanish (exists_ne_zero_of_pivotL1Norm_ne_zero h_ne)
    simp [h_zero]
  | succ i ih =>
    lift l to Fin 𝔰.ϱ using (by lia)
    -- Each piece is an integral over floor `l` of an integral over the floors from `l + 1` to `a`.
    have h_piece (a : Fin 𝔰.ϱ) :
        ∫⁻ σ, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) =
          ∫⁻ σ, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
            ∂descConv F.floorMeasure (l + 1) (a - l) ∂F.floorMeasure l := by
      have h_meas : Measurable fun σ : T.G ↦ F.deepModulus x D k a (σ * g) := by fun_prop
      simp only [descConv, lintegral_mconv_symm h_meas, mul_assoc]
    rw [Finset.sum_congr rfl fun a _ ↦ h_piece a, ← lintegral_finsetSum _ (by fun_prop)]
    rw [pivotL1Norm]
    refine lintegral_mono_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
    by_cases h_first : D ≤ F.depth l (σ * g) x
    · -- The integrand is the term `a = l` of the sum.
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ zero_le) (a := l) (by simp))
      simp [descConv, deepModulus, h_first, mul_assoc]
    · -- The depth on floor `l` is the same at all `τ * (σ * g)`, so a later vector is deep.
      have h_later : ∀ τ ∈ floorGroup (l + 1), k (τ * (σ * g)) (τ * (σ * g * x)) ≠ 0 →
          ∃ a : Fin 𝔰.ϱ, l.val + 1 ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
        intro τ hτ h_ne
        have h_mem : τ * σ ∈ floorGroup l.val := mul_mem (floorGroup_anti l.val.le_succ hτ) hσ
        have h_same : F.depth l (τ * (σ * g)) x = F.depth l (σ * g) x :=
          depth_mul_left (mem_partialUnitriangularGroup_of_mem_floorGroup hτ)
        obtain ⟨a, hla, h_depth⟩ : ∃ a : Fin 𝔰.ϱ, l.val ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
          simpa only [mul_assoc] using h_deep (τ * σ) h_mem (by simpa only [mul_assoc] using h_ne)
        refine ⟨a, Nat.lt_of_le_of_ne hla fun h_eq ↦ h_first ?_, h_depth⟩
        rwa [← Fin.ext h_eq, h_same] at h_depth
      have h_len (a : Fin 𝔰.ϱ) (ha : l.val + 1 ≤ a) : a.val - (l + 1) + 1 = a - l := by lia
      calc ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ
          ≤ F.pivotL1Norm (l + 1) k (σ * g) (σ * g * x) := by
            grw [hK.enorm_partialCorrelation_le, mul_assoc]
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val + 1 ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            (ih h_later (by lia)).trans_eq
              (Finset.sum_congr rfl fun a ha ↦ by rw [h_len a (mem_filter.1 ha).2])
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            sum_le_sum_of_subset (monotone_filter_right _ fun a _ ↦ Nat.le_of_succ_le)

/-- One piece of the cut. Let `Γ` be a gauge with constant Λ = `Γ.loss`, `k` a pairing kernel for
`j` and `d`, `x` a position, `l ≤ a` and `g` a point. The piece is the integral of
`F.deepModulus x ε⁻¹ k a (σ g)` in σ over the floors from `l` to `a`. Its square is at most ε^s
Λ^(10⁴ n ϱ) times the sum `F.weightedSquareSum k x l g` of the weighted squares from floor `l` on,
divided by the weight of length `l` at `g`. Here n = `𝔰.n`, and s = `F.volumeExponent` is the power
of the inverse depths in the weight `F.depthWeight`. -/
lemma Gauge.lintegral_deepModulus_sq_le {x : T.G} (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G}
    {l : ℕ} {a : Fin 𝔰.ϱ} (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions) (hla : l ≤ a)
    (ε : ℝ≥0∞) (g : T.G) :
    (∫⁻ σ : T.G, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2 ≤
      ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
        (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cauchy–Schwarz against the inverse weight of length `a + 1`, whose integral is bounded by a
  -- power of Λ times `(F.depthWeight l g x)⁻¹`. The gain ε^s comes from `1 ≤ ε * F.depth a y x`,
  -- which holds where the deep modulus is not zero.
  have h_point (y : T.G) : F.deepModulus x ε⁻¹ k a y ^ 2 ≤
      ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
    by_cases h_zero : F.deepModulus x ε⁻¹ k a y = 0
    · simp [h_zero]
    obtain ⟨h_depth, h_ne⟩ : ε⁻¹ ≤ F.depth a y x ∧ F.partialCorrelation (a + 1) k y (y * x) ≠
      0 := by
      simpa [deepModulus] using h_zero
    have h_inv : F.invDepthWeight (a + 1) x y = (F.depthWeight (a + 1) y x)⁻¹ := by
      simp [invDepthWeight, hK.isNear_of_partialCorrelation_ne_zero h_ne]
    have h_gain : 1 ≤ ε * F.depth a y x := by
      rwa [ENNReal.inv_le_iff_le_mul (by simp [depth_ne_top]) (by simp [depth_ne_zero])] at h_depth
    calc F.deepModulus x ε⁻¹ k a y ^ 2
        ≤ (ε * F.depth a y x) ^ F.volumeExponent * ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ ^
          2 := by
          grw [← h_gain]
          simp [deepModulus, h_depth]
      _ = ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
          rw [h_inv, mul_pow, ← depthWeight_div_succ, div_eq_mul_inv]
          ring
  -- Write `a = l + i`, so that the integrals run over `i + 1` floors.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a.val = l + i := Nat.exists_eq_add_of_le hla
  have h_len : a.val - l = i := by lia
  have h_weight : ∫⁻ σ, F.invDepthWeight (a + 1) x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹ := by
    have h_pow : (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ (i + 1) ≤ (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ :=
      pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (by lia)
    have h_inv : F.invDepthWeight l x g ≤ (F.depthWeight l g x)⁻¹ := Set.indicator_le_self _ _ g
    grw [hi, add_assoc, Γ.lintegral_invDepthWeight_descConv_le hx (by lia), h_pow, h_inv]
  have h_square : ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
    grw [hi, hK.lintegral_weightedSquare_le_weightedSquareSum (by lia)]
  calc (∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2
      ≤ (∫⁻ σ, ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x (σ * g)
            ∂descConv F.floorMeasure l (i + 1)) *
          ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) := by
        rw [h_len]
        exact sq_lintegral_le (by fun_prop) (by fun_prop) fun σ ↦ h_point (σ * g)
    _ ≤ ε ^ F.volumeExponent * ((Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹) *
          F.weightedSquareSum k x l g := by
        grw [lintegral_const_mul _ (by fun_prop), h_weight, h_square]
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- **Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel
(`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some
vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.pivotL1Norm`, the
integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most
`ε ^ F.volumeExponent` times `Γ.floorsConst` times the sum of the weighted squared correlations from
floor `l` on, divided by the weight `F.depthWeight` of length `l`. -/
theorem Gauge.pivotL1Norm_sq_le_of_deep {k : T.G → T.G → ℂ} {d g : T.G} {ε : ℝ≥0∞} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ ε⁻¹ ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ^ 2 ≤ ε ^ F.volumeExponent * Γ.floorsConst *
      (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cut into at most `𝔰.ϱ` pieces, each at most the square root of `B`.
  let B : ℝ≥0∞ := ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
    (F.weightedSquareSum k x l g / F.depthWeight l g x)
  have h_piece (a : Fin 𝔰.ϱ) (hla : l ≤ a) :
      ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) ≤
        B ^ (2 : ℝ)⁻¹ :=
    (le_rpow_inv_iff two_pos).2 (mod_cast Γ.lintegral_deepModulus_sq_le hK hx hla ε g)
  have h_sum : F.pivotL1Norm l k g (g * x) ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by
    calc F.pivotL1Norm l k g (g * x)
        ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
            ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) :=
          hK.pivotL1Norm_le_sum_deepModulus h_deep
      _ ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val, B ^ (2 : ℝ)⁻¹ :=
          sum_le_sum fun a ha ↦ h_piece a (mem_filter.1 ha).2
      _ ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by grw [sum_const, nsmul_eq_mul, card_finset_fin_le]
  have h_count : (𝔰.ϱ : ℝ≥0∞) ≤ Γ.loss ^ 𝔰.ϱ := by
    grw [← Γ.two_le_loss]
    exact_mod_cast 𝔰.ϱ.lt_two_pow_self.le
  have h_const : (Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ ≤ Γ.floorsConst := by
    have h_exp : 𝔰.ϱ * 2 + 10 ^ 4 * 𝔰.n * 𝔰.ϱ ≤ 10 ^ 6 * 𝔰.n ^ 3 := by lia
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ Γ.one_le_loss h_exp
  calc F.pivotL1Norm l k g (g * x) ^ 2
      ≤ (Γ.loss ^ 𝔰.ϱ) ^ 2 * (B ^ (2 : ℝ)⁻¹) ^ 2 := by grw [h_sum, h_count, mul_pow]
    _ = (Γ.loss ^ 𝔰.ϱ) ^ 2 * B := by
        have h_sq : (B ^ (2 : ℝ)⁻¹) ^ 2 = B := rpow_inv_natCast_pow two_ne_zero B
        rw [h_sq]
    _ = ε ^ F.volumeExponent * ((Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ) *
          (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
        simp only [B]
        ring
    _ ≤ _ := by grw [h_const]

/-- One position, no gain. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` any
sequence of units, `x` a position and `F.groupMeasure` a Haar measure. Let `V` bound the mass of
floor `j`: for every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`.
Then Cauchy–Schwarz on floor `j` for each of the two factors `F.pivotL1Norm` gives `F.formMajorant
j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x`. -/
theorem Gauge.formMajorant_sq_le_of_floorMassLe (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) :
    F.formMajorant j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- Each pivot costs a factor `V`; the constant `Γ.floorsConst ≥ 1` is not needed.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y _ ↦ ?_
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio j p q)
  let z : T.G := (weylElem j p)⁻¹ * y
  have h_pivot {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (g : T.G) :
      F.pivotL1Norm j k g (g * x) ^ 2 ≤
        V * (F.weightedSquareSum k x j g / F.depthWeight j g x) := by
    grw [hK.pivotL1Norm_sq_le_of_floorMassLe_one h_vol, lintegral_partialCorrelation_sq_le hj]
  have h_const : 1 ≤ Γ.floorsConst := one_le_pow₀ Γ.one_le_loss
  calc (F.pivotL1Norm j k₁ y (y * x) * F.pivotL1Norm j k₂ z (z * x)) ^ 2
      ≤ V * (F.weightedSquareSum k₁ x j y / F.depthWeight j y x) *
          (V * (F.weightedSquareSum k₂ x j z / F.depthWeight j z x)) := by
        grw [mul_pow, h_pivot (Γ.isPairingKernel_frameCorrelation_one hk j),
          h_pivot (Γ.isPairingKernel_frameCorrelation hk j p q)]
    _ = V ^ 2 * 1 * (F.weightedSquareSum k₁ x j y / F.depthWeight j y x) *
          (F.weightedSquareSum k₂ x j z / F.depthWeight j z x) := by ring
    _ ≤ _ := by grw [h_const]

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` a second sequence of units,
`x` a position and `F.groupMeasure` a Haar measure. Let `V ≥ 1` bound the mass of floor `j`: for
every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`. Suppose that
every active point g has a floor a ≥ j with `σ⁻¹ ≤ F.depth a g x`. Then the square of the majorant
`F.formMajorant j p q W x` of the form at `x` is at most `σ ^ F.volumeExponent * V ^ 2` times
`Γ.weightedSquareProduct`, the product of the second moments of the two correlations with its
constants. -/
theorem Gauge.formMajorant_sq_le_of_hasDeepVector (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V) (h_deep : F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- The second pivot is bounded by the mass `V`, the first by the lemma on a deep vector.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y h_ne ↦ ?_
  have ker₁ : F.IsPairingKernel j (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  grw [mul_pow, ker₂.pivotL1Norm_sq_le_of_floorMassLe_one h_vol,
    lintegral_partialCorrelation_sq_le hj]
  -- The second modulus is not zero, so for some `τ` the function `W` vanishes at neither of the
  -- translates by `τ` of the two points.
  obtain ⟨τ, hτ, hτ_ne⟩ : ∃ τ ∈ floorGroup j, frameCorrelation W (weylRatio j p q)
      (τ * ((weylElem j p)⁻¹ * y)) (τ * ((weylElem j p)⁻¹ * y * x)) ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (right_ne_zero_of_mul h_ne)
  have h_ne_p : W (τ * ((weylElem j p)⁻¹ * y)) ≠ 0 := fun h ↦ hτ_ne (by simp [h])
  have h_ne_q : W (τ * ((weylElem j q)⁻¹ * (y * x))) ≠ 0 := fun h ↦
    hτ_ne (by simp [weylRatio, weylElem_mul_left_comm hτ, h, mul_assoc])
  -- Hence both points are near at `j` along the whole orbit of `y` under `floorGroup j`.
  have h_near {ρ : T.G} (hρ : ρ ∈ floorGroup j) {r : ℕ → Aˣ} {z : T.G}
      (hz : W (τ * ((weylElem j r)⁻¹ * z)) ≠ 0) : F.IsNear j ((weylElem j r)⁻¹ * (ρ * z)) := by
    refine .of_floorGroup_mul (hk.isNear_of_ne_zero ?_) (div_mem hτ hρ)
    simpa [weylElem_mul_left_comm hρ, div_eq_mul_inv, mul_assoc] using hz
  have h_deep_orbit (ρ : T.G) (hρ : ρ ∈ floorGroup j)
      (h_pair : frameCorrelation W 1 (ρ * y) (ρ * (y * x)) ≠ 0) :
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ σ⁻¹ ≤ F.depth a (ρ * y) x := by
    have h_inner : ⟪W (ρ * y), W (ρ * y * x)⟫_ℂ ≠ 0 := by simpa [mul_assoc] using h_pair
    have h_near_q : F.IsNear j ((weylElem j q)⁻¹ * (ρ * y * x)) := by
      simpa only [mul_assoc] using h_near hρ h_ne_q
    exact h_deep (ρ * y) ⟨h_inner, h_near hρ h_ne_p, h_near_q⟩
  grw [Γ.pivotL1Norm_sq_le_of_deep ker₁ hx h_deep_orbit, ← le_self_pow hV two_ne_zero]
  exact le_of_eq (by ring)

/-- Parseval's inequality along the last vector of two heads. Let `W` be a cut Bessel function, `p`
a head of length i + 1 ≤ ϱ, `q` a second sequence of units, and
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit` a unit. On the Heisenberg group of floor `i` the characters
of the two points differ by the frequency `-ξ p_i`. Write the correlation for
`frameCorrelation W (weylRatio (i + 1) p q)`. For `n` in this group let `Φ n` vanish unless
`w_p n g` is near at `i + 1`, and be at most `C` times the squared correlation from floor `i + 1` on
at `(n g, n y)`. Then the integral of `Φ` is at most `C` times
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex`, `F.floorModulus i (p i)⁻¹`, `Γ.floorsConst` and
the squared L² norm of the correlation on the next floor. -/
lemma Gauge.lintegral_heisenbergMeasure_le_of_heads (hk : F.IsCut W) {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ)
    (hp : Γ.IsHead (i + 1) p) (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val))
    (g y : T.G) {Φ : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hΦ : ∀ n ∈ floorUnipotent i, Φ n ≠ 0 → F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧
      Φ n ≤ C * ‖F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q))
        (n * g) (n * y)‖ₑ ^ 2) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure i ≤
      C * ((P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ *
        Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure (i + 1)) := by
  -- Apply Parseval's inequality `Gauge.parseval_heisenbergMeasure_le`, with frequency `-ξ p_i`
  -- and scale `p_i⁻¹`, to the set `S` of the `n` at which both `w_p n g` and `n g` are near.
  lift i to Fin 𝔰.ϱ using hi
  let d : T.G := weylRatio (i + 1) p q
  let k : T.G → T.G → ℂ := frameCorrelation W d
  have ker₂ : F.IsPairingKernel (i + 1) k d := Γ.isPairingKernel_frameCorrelation hk (i + 1) p q
  let S : Set T.G := {n ∈ floorUnipotent i |
    F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧ F.IsNear (i + 1) (n * g)}
  have h_twist (s : T.G) (hs : s ∈ floorUnipotent i) :
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ 1)) =
        (-ξ * p i).val * simpleRootSum s := by
    rw [simpleRootSum_weylRatio_conj i hs le_rfl, ite_eq_left i.val.lt_succ_self, pow_one]
    simp only [Units.val_mul, Units.val_neg, hξ, div_eq_mul_inv]
    linear_combination (F.levelUnit⁻¹.val * simpleRootSum s) * (p i).inv_mul
  have h_supp (n : T.G) (hn : n ∈ floorUnipotent i) (h_ne : Φ n ≠ 0) :
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (i + 1) k (n ^ 1 * g) (n * y)‖ₑ ^ 2 := by
    obtain ⟨h_near, h_le⟩ : F.IsNear (i + 1) (weylElem (i + 1) p * (n * g)) ∧
        Φ n ≤ C * ‖F.partialCorrelation (i + 1) k (n * g) (n * y)‖ₑ ^ 2 := hΦ n hn h_ne
    have h_up : F.partialCorrelation (i + 1) k (n * g) (n * y) ≠ 0 :=
      fun h ↦ h_ne (by simpa [h] using h_le)
    exact ⟨⟨hn, h_near, ker₂.isNear_of_partialCorrelation_ne_zero h_up⟩, by rwa [pow_one]⟩
  -- For `n` in `S`, some `t` in `floorGroup (i + 1)` moves `n g` to size `99 n²`, and the entry
  -- `p_i` of the head has size `10 n`.
  have h_move (n : T.G) (hn : n ∈ S) : ∃ t ∈ floorGroup (i + 1),
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * n * g).val.val := by
    obtain ⟨-, h_weyl, h_near⟩ := hn
    obtain ⟨t, ht, -, h_size⟩ : ∃ t ∈ floorGroup (i + 1),
        Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (t * (weylElem (i + 1) p * (n * g))).val.val ∧
        Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * (n * g)).val.val := by
      simpa only [inv_mul_cancel_left] using
        Γ.exists_hasMatrixSize_of_isNear i.isLt hp h_weyl (by simpa using h_near)
    exact ⟨t, ht, by rwa [mul_assoc]⟩
  have h_head (n : T.G) (hn : n ∈ S) : (p i).val ∈ Γ.ofSize (10 * 𝔰.n) := by
    obtain ⟨-, ⟨s, h_box⟩, h_near⟩ := hn
    have h_near' :
        F.IsNear (i + 1) ((weylElem (i + 1) p)⁻¹ * (weylElem (i + 1) p * (n * g))) := by
      simpa using h_near
    exact (Size.head_entries_mem_ofSize Γ.hasMatrixSize_boxSet i.isLt h_near' h_box hp .refl).1
  have h_centre (n₀ : T.G) (hn₀ : n₀ ∈ S) : ∃ t₀ ∈ partialUnitriangularGroup (i + 1) ⊓ floorGroup i,
      ∃ u ∈ unipotentBelow (i + 1), Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t₀ * u * g).val.val ∧
        ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
          CongrBelow i (((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar i) 1) v ∧
          (p i)⁻¹⁻¹.val • v ∈ Γ.vecsOfSize (999 * 𝔰.n ^ 2) := by
    obtain ⟨t₀, ht₀, h_size₀⟩ := h_move n₀ hn₀
    obtain ⟨⟨-, hn₀_low⟩, -⟩ := hn₀
    have ht₀_mem : t₀ ∈ partialUnitriangularGroup (i + 1) ⊓ floorGroup i :=
      ⟨mem_partialUnitriangularGroup_of_mem_floorGroup ht₀, floorGroup_anti i.val.le_succ ht₀⟩
    refine ⟨t₀, ht₀_mem, n₀, hn₀_low, h_size₀, fun n hn ↦ ?_⟩
    obtain ⟨t, ht, h_size⟩ := h_move n hn
    -- The column is its own lift; it has size `198 n² + 6`, so `p_i` times it has size `999 n²`.
    let v : 𝔰.BesselIndex → A := ((t₀ * n₀ * (t₀ * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar i) 1
    have hv : v ∈ Γ.vecsOfSize (2 * (99 * 𝔰.n ^ 2) + 6) :=
      Γ.sub_one_mulVec_eStar_mem_vecsOfSize ht₀ ht h_size₀ h_size
    refine ⟨v, fun _ _ ↦ rfl, fun c ↦ ?_⟩
    rw [inv_inv]
    exact Γ.mem_ofSize_mono (Γ.mul_mem_ofSize (h_head n hn) (hv c))
  have h_modulus : P.modulus (↑(-ξ * p i) * ↑(p i)⁻¹) = P.modulus ξ := by simp
  have h_exp : 100 * 𝔰.n * (99 * 𝔰.n ^ 2 + 999 * 𝔰.n ^ 2 + 31) ≤ 10 ^ 6 * 𝔰.n ^ 3 := by
    have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
    linarith
  grw [Γ.parseval_heisenbergMeasure_le i (-ξ * p i) (p i)⁻¹ 1 C ker₂ g y h_twist h_supp
    h_centre, h_modulus, pow_le_pow_right₀ Γ.one_le_loss h_exp]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealPlaceGauge
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
namespace GRHReadable.Set end GRHReadable.Set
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

/-!
## The place datum and the gauge at the complex place

`∗ₘ` is convolution of measures. In comments 𝖴 is the unipotent group `New.Shape.Form.besselU` and H
the image of `U(κ)` in `G₁`.
-/

section RealPlaceGauge

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Metric _root_.Fintype _root_.ENNReal _root_.GRHReadable.New.RealPlace _root_.Sum _root_.Metric.Sum _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.WithLp

variable (𝔰 : Shape) (ρ : ℝ)

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- The convolution `groupMeasure` of the Heisenberg and floor measures of all floors of the place
datum at `ℂ` is `haarRatio` times the Haar measure of `G₁`. -/
lemma RealPlaceSizes.groupMeasure_eq_haarRatio_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure = hF.haarRatio • volume :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose_spec

/-- Assume the numerical hypotheses `hF`. The constant `haarRatio`, the ratio of the measure
`groupMeasure` of the place datum at ℂ to the Haar measure of `G₁`, is at most `volU r / volU k`, a
ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.haarRatio ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
  -- Haar measure is invariant under inversion. Compare the measures of a ball.
  have h_inv : hF.complexData.groupMeasure.inv = hF.haarRatio • volume := by
    simp [hF.groupMeasure_eq_haarRatio_smul, Measure.inv, Measure.map_smul,
      measurable_inv.aemeasurable]
  have h_smul_le : hF.haarRatio • (volume : Measure 𝔰.G₁) ≤
      ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume :=
    h_inv.symm.trans_le hF.inv_groupMeasure_le
  let B : Set 𝔰.G₁ := {g | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 2}
  have hB_ne_zero : volume B ≠ 0 := measure_sublevel_ne_zero volume
  have hB_ne_top : volume B ≠ ∞ := (isCompact_U_norm_le (J := 𝔰.J₁) 2).measure_ne_top
  have h_le : hF.haarRatio * volume B ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) * volume B :=
    h_smul_le B
  exact (ENNReal.mul_le_mul_iff_left hB_ne_zero hB_ne_top).1 h_le

open _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Shape in
/-- Assume the numerical hypotheses `hF`. Let `f` be a measurable function on `G₁` that is invariant
on the left under the unipotent group 𝖴 = `besselU`. Its integral against the convolution
`quotientMeasureFrom 0` of the floor measures of the place datum `complexData` at `ℂ` is `haarRatio`
times its integral against `besselQuotMeasure`, which integrates over `𝖴 \ G₁`. -/
lemma RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul (hF : RealPlaceSizes 𝔰 ρ s b)
    {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) (h_inv : besselU.FixesLeft f) :
    ∫⁻ g : 𝔰.G₁, f g ∂hF.complexData.quotientMeasureFrom 0 =
      hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
  -- `groupMeasure` is `du ∗ θ`, with `θ` the convolution of the measures of the floors. So
  -- `(g, u) ↦ u g` carries `θ × du` to `haarRatio` times Haar measure, and `θ` represents the
  -- quotient of that measure by 𝖴.
  set θ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0 with hθ
  have h_conv : 𝔰.besselHaar.map .val ∗ₘ θ = hF.haarRatio • volume := by
    simpa [hθ, partialGroupMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
      hF.groupMeasure_eq_haarRatio_smul
  have h_incl : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ ((p.2 : 𝔰.G₁), p.1))
      (θ.prod 𝔰.besselHaar) ((𝔰.besselHaar.map .val).prod θ) := by
    have h_val : MeasurePreserving Subtype.val 𝔰.besselHaar (𝔰.besselHaar.map .val) :=
      measurable_subtype_coe.measurePreserving _
    exact (h_val.prod (.id θ)).comp measurePreserving_swap
  have h_mul : MeasurePreserving (fun p : 𝔰.G₁ × 𝔰.G₁ ↦ p.1 * p.2)
      ((𝔰.besselHaar.map .val).prod θ) (hF.haarRatio • volume) := ⟨measurable_mul, h_conv⟩
  have h_unfold : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ p.2 • p.1) (θ.prod 𝔰.besselHaar)
      (hF.haarRatio • volume) := h_mul.comp h_incl
  have h_law : ProbabilityTheory.IdentDistrib f f
      (orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume)) θ :=
    identDistrib_orbitMeasure_of_unfold (.id _) h_unfold hf measurable_id fun u ↦ h_inv u u.2
  calc ∫⁻ g : 𝔰.G₁, f g ∂θ
      = ∫⁻ g : 𝔰.G₁, f g ∂orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume) :=
        h_law.lintegral_eq.symm
    _ = hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
        simp [withDensity_smul_measure]

open _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Shape in
/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. The measure `groupMeasure`
of the place datum `complexData` at `ℂ` is a number `haarRatio`, neither `0` nor `∞`, times the Haar
measure `volume` of `G₁`. For measurable `f` invariant on the left under 𝖴, the integral of `f`
against `quotientMeasureFrom 0 = θ_(ϱ+1) ∗ ⋯ ∗ θ_0`, the product of the measures of the floors, is
`haarRatio` times its integral against `besselQuotMeasure`, the Haar measure weighted by a cutoff
for 𝖴. Moreover `haarRatio` is at most `volU r / volU k`, a ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
    hF.complexData.groupMeasure = hF.haarRatio • volume ∧
    (∀ f : 𝔰.G₁ → ℝ≥0∞, Measurable f → besselU.FixesLeft f →
      ∫⁻ g : (𝔰.middleGram (1 : ℂ)).G, f g ∂hF.complexData.quotientMeasureFrom 0 =
        hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure) ∧
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  have h_smul : hF.complexData.groupMeasure = hF.haarRatio • volume :=
    hF.groupMeasure_eq_haarRatio_smul
  have h_ne_zero : hF.haarRatio ≠ 0 := fun h_zero ↦ by
    simp [h_zero, partialGroupMeasure_ne_zero] at h_smul
  refine ⟨⟨h_ne_zero, (hF.haarRatio_le.trans_lt ofReal_lt_top).ne⟩, h_smul,
    fun f ↦ hF.lintegral_quotientMeasureFrom_eq_haarRatio_mul, ?_⟩
  have hk : 0 < volU 𝔰.k := volU_pos 𝔰.k
  have hr : 0 < volU 𝔰.r := volU_pos 𝔰.r
  calc ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio
      ≤ ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
        grw [hF.haarRatio_le]
    _ = 1 := by
        rw [← ofReal_mul (div_pos hk hr).le, div_mul_div_cancel₀ hr.ne', div_self hk.ne',
          ofReal_one]

/-- The measure `groupMeasure` of the place datum at `ℂ` is a Haar measure on `G₁`. -/
instance instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData : hF.complexData.groupMeasure.IsHaarMeasure := by
  simp [hF.haarRatio_ne_zero_and_groupMeasure_eq_smul, IsHaarMeasure.smul]

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open _root_.GRHReadable.New.Fock _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder _root_.ProbabilityTheory _root_.Complex _root_.EuclideanSpace _root_.GRHReadable.New.Floors.Size

/-! ### Lengths and the depth at the complex place -/

/-- The length at the point g of the class of y modulo the e_b, b < l: the infimum of the lengths
at g of its lifts. -/
def inducedLength (g : 𝔰.G₁) (l : ℕ) (y : 𝔰.BesselIndex → ℂ) : ℝ :=
  ⨅ y' : {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'}, lengthAt g y'

/-- The depth of e_a at the points g and g': the infimum of |ζ|_g² + |ζ|_g'², for the lengths
`inducedLength` modulo the e_b, b < a, over the ζ orthogonal to these e_b with ⟨e_a, ζ⟩ = 1. The
product ⟨e_a, ζ⟩ is the coordinate of ζ at e*_a. -/
def realDepth (a : Fin 𝔰.ϱ) (g g' : 𝔰.G₁) : ℝ :=
  ⨅ ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1},
    inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2

section Depth

variable {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {l : ℕ} {y : 𝔰.BesselIndex → ℂ} {t : ℝ}

lemma inducedLength_nonneg : 0 ≤ inducedLength g l y := Real.iInf_nonneg fun _ ↦ lengthAt_nonneg

lemma realDepth_nonneg : 0 ≤ realDepth a g g' := Real.iInf_nonneg fun _ ↦ by positivity

/-- The squared induced length of y at g is below t exactly if some lift y' of its class modulo the
e_b, b < l, has squared length below t at g. -/
lemma inducedLength_sq_lt_iff :
    inducedLength g l y ^ 2 < t ↔
      ∃ y' : 𝔰.BesselIndex → ℂ, CongrBelow l y y' ∧ lengthAt g y' ^ 2 < t := by
  have : Nonempty {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'} := ⟨y, .refl l y⟩
  rw [← lt_sqrt inducedLength_nonneg, inducedLength,
    ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ lengthAt_nonneg⟩]
  simp [lt_sqrt lengthAt_nonneg]

/-- The depth of the basis vector e_a at the points g and g' is below t exactly if there are a
vector ζ orthogonal to the e_b, b < a, with ⟨e_a, ζ⟩ = 1 and a vector ζ' congruent to ζ modulo these
e_b such that |g⁻¹ ζ|² + |g'⁻¹ ζ'|² < t in the Euclidean length. -/
lemma realDepth_lt_iff {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {t : ℝ} :
    realDepth a g g' < t ↔
      ∃ ζ ζ' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ CongrBelow a ζ ζ' ∧
        lengthAt g ζ ^ 2 + lengthAt g' ζ' ^ 2 < t := by
  have : Nonempty {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1} :=
    ⟨Pi.single (eStar a) 1, fun b hb ↦ by simp [Fin.ne_of_lt hb], by simp⟩
  have h_bdd : BddBelow (range
      fun ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1} ↦
        inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2) :=
    ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
  rw [realDepth, ciInf_lt_iff h_bdd]
  constructor
  · -- Choose a lift `ζ₁` at `g`, then a lift `ζ₂` at `g'`.
    rintro ⟨⟨ζ, h_orth, h_one⟩, h_lt⟩
    obtain ⟨ζ₁, h₁, h_lt₁⟩ : ∃ ζ₁ : 𝔰.BesselIndex → ℂ, CongrBelow a ζ ζ₁ ∧
        lengthAt g ζ₁ ^ 2 < t - inducedLength g' a ζ ^ 2 :=
      inducedLength_sq_lt_iff.1 (lt_sub_iff_add_lt.2 h_lt)
    obtain ⟨ζ₂, h₂, h_lt₂⟩ : ∃ ζ₂ : 𝔰.BesselIndex → ℂ, CongrBelow a ζ ζ₂ ∧
        lengthAt g' ζ₂ ^ 2 < t - lengthAt g ζ₁ ^ 2 :=
      inducedLength_sq_lt_iff.1 (lt_sub_comm.1 h_lt₁)
    have h_orth₁ : IsOrthogonalBelow a ζ₁ := h_orth.of_congrBelow h₁ a.isLt.le
    have h_one₁ : ζ₁ (eStar a) = 1 := (h₁.apply_eStar a.isLt.le a).trans h_one
    exact ⟨ζ₁, ζ₂, h_orth₁, h_one₁, h₁.symm.trans h₂, lt_sub_iff_add_lt'.1 h_lt₂⟩
  · rintro ⟨ζ, ζ', h_orth, h_one, h_congr, h_lt⟩
    have h_lt₂ : inducedLength g' a ζ ^ 2 < t - lengthAt g ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ', h_congr, lt_sub_iff_add_lt'.2 h_lt⟩
    have h_lt₁ : inducedLength g a ζ ^ 2 < t - inducedLength g' a ζ ^ 2 :=
      inducedLength_sq_lt_iff.2 ⟨ζ, .refl a ζ, lt_sub_comm.1 h_lt₂⟩
    exact ⟨⟨ζ, h_orth, h_one⟩, lt_sub_iff_add_lt.1 h_lt₁⟩

/-- Assume the numerical hypotheses `hF`. For the place datum `complexData` at ℂ, the set
`stableProducts a x y` of products with e_a (see `mem_stableProducts_iff`) is the disc of the c ∈ ℂ
with ‖c‖² d < 1. Here d = `realDepth a x (x * y)` is the depth of e_a at the points x and x y. -/
lemma RealPlaceSizes.stableProducts_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.stableProducts a x y = {c : ℂ | ‖c‖ ^ 2 * realDepth a x (x * y) < 1} := by
  -- For c ≠ 0 write ω = c ζ with ⟨e_a, ζ⟩ = 1; the bound 1 on the squared lengths becomes 1 / |c|².
  ext c
  rw [hF.mem_stableProducts_iff, mem_ofPred_eq]
  obtain rfl | hc := eq_or_ne c 0
  · exact iff_of_true ⟨0, 0, fun _ _ ↦ rfl, rfl, .refl a 0, by simp [lengthAt]⟩ (by simp)
  have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
  rw [← lt_div_iff₀' hc_pos, realDepth_lt_iff]
  constructor
  · rintro ⟨ω, ω', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c⁻¹ • ω, c⁻¹ • ω', h_orth.smul _, by simp [h_val, hc], h_congr.smul _, ?_⟩
    rw [lengthAt_smul, lengthAt_smul, lt_div_iff₀' hc_pos, norm_inv]
    field_simp
    exact h_lt
  · rintro ⟨ζ, ζ', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c • ζ, c • ζ', h_orth.smul _, by simp [h_val], h_congr.smul _, ?_⟩
    rwa [lengthAt_smul, lengthAt_smul, mul_pow, mul_pow, ← mul_add, ← lt_div_iff₀' hc_pos]

/-- At ℂ the depth `PlaceData.depth a x y`, the inverse area of the set `stableProducts a x y`, is
the depth `realDepth` of e_a at the points x and x y, divided by π. -/
lemma RealPlaceSizes.depth_eq (hF : RealPlaceSizes 𝔰 ρ s b) (a : Fin 𝔰.ϱ) (x y : 𝔰.G₁) :
    hF.complexData.depth a x y = ENNReal.ofReal (realDepth a x (x * y) / π) := by
  rw [PlaceData.depth, hF.stableProducts_eq]
  set d : ℝ := realDepth a x (x * y)
  obtain h_zero | h_pos : 0 = d ∨ 0 < d :=
    (realDepth_nonneg (a := a) (g := x) (g' := x * y)).eq_or_lt
  · simp [← h_zero]
  have h_ball : {c : ℂ | ‖c‖ ^ 2 * d < 1} = ball 0 √(1 / d) := by
    ext c
    rw [mem_ball_zero_iff, lt_sqrt (norm_nonneg c), lt_div_iff₀ h_pos, mem_ofPred_eq]
  have h_area : volume (ball (0 : ℂ) √(1 / d)) = ENNReal.ofReal (π / d) := by
    rw [← addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_ofReal_pi_mul_sq (sqrt_nonneg _),
      sq_sqrt (by positivity), mul_one_div]
  rw [h_ball, h_area, ← ofReal_inv_of_pos (by positivity), inv_div]

end Depth

end New.Floors

end RealPlaceGauge

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Shells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable [F.groupMeasure.IsHaarMeasure] {Γ : Gauge F} {j r : ℕ} {p q : ℕ → Aˣ}
  {W : T.G → EuclideanSpace ℂ I} {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

/-- Let `S ⊆ T.G` be a shell of height `height` for the gauge `Γ` and the sequences of units `p`,
`q`. Let `j ≤ 𝔰.ϱ`, and let `W` be a cut Bessel function (`F.IsCut W`). Only `q` is assumed to be a
head of length `j` for `Γ`. Suppose `f` has the gain `e` at each `x ∈ S`, that is, `f x ^ 2 ≤ e ^
2 * Γ.weightedSquareProduct j p q W x`. Then `F.headDensity j p q` times the integral of `f` over
`S` is at most `e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
F.shellNormalization W`. -/
theorem Gauge.IsShell.setLIntegral_le {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hq : Γ.IsHead j q)
    (h_gain : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
        W := by
  obtain ⟨𝒢, h_card, h_subset, h_lambda⟩ : ∃ 𝒢 : Finset (Gauge F),
      (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧ S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧
        ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2 := hS.exists_cover
  let B : ℝ≥0∞ := e * (Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss) *
    height ^ (50000 * 𝔰.n ^ 2) * F.shellNormalization W
  -- Cauchy–Schwarz and the bound for one frame cost powers of `Γ.loss` and `Γ'.loss`.
  have h_piece (Γ' : 𝒢) :
      F.headDensity j p q * ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure ≤ B := by
    have h_gain_piece : ∀ x ∈ S ∩ Γ'.val.positionsOfSize,
        f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x := fun x hx ↦ h_gain x hx.1
    grw [Γ.headDensity_mul_lintegral_le_mul_pairingNormSq Γ' hW hj hq Set.inter_subset_right
      h_gain_piece,
      h_lambda Γ' Γ'.prop]
    simp only [B, shellNormalization]
    exact le_of_eq (by ring)
  have h_cover : S ⊆ ⋃ Γ' : 𝒢, S ∩ Γ'.val.positionsOfSize := fun x hx ↦ by
    obtain ⟨Γ', hΓ', h_close⟩ := Set.mem_iUnion₂.1 (h_subset hx)
    exact Set.mem_iUnion.2 ⟨⟨Γ', hΓ'⟩, hx, h_close⟩
  have h_scale : Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ.loss ^ (25000 * 𝔰.n ^ 2) * Γ.loss * Γ.loss ≤
      Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) := by
    rw [← pow_add, ← pow_succ, ← pow_succ]
    exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
  have h_height : height ^ (50000 * 𝔰.n ^ 2) * height ^ (9 * 𝔰.n) ≤
      height ^ (10 ^ 5 * 𝔰.n ^ 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS.one_le_height (by lia)
  calc F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure
      ≤ ∑' Γ' : 𝒢, F.headDensity j p q *
          ∫⁻ x in S ∩ Γ'.val.positionsOfSize, f x ∂F.groupMeasure := by
        grw [lintegral_mono_set h_cover, lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ #𝒢 * B := by
        grw [ENNReal.tsum_le_tsum h_piece]
        simp
    _ ≤ e * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization
      W := by
        grw [h_card, Γ.two_le_loss, ← h_scale, ← h_height]
        simp only [B]
        exact le_of_eq (by ring)

/-- Let `S` be a shell of height `height` for the gauge `Γ` and `p`, `q`. Let `j ≤ 𝔰.ϱ`, and let
`p`, `q` be heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and
let `V ≥ 1` with `F.FloorMassLe j V 1`. Let `height > Γ.loss ^ (2400 * 𝔰.n ^ 2)`, and let
`τ ^ (800 * 𝔰.n ^ 2) = height⁻¹`. Then `F.headDensity j p q` times the integral of
`F.formMajorant j p q W` over `S` is at most `V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n
^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) * F.shellNormalization W`. -/
theorem Gauge.IsShell.setLIntegral_formMajorant_le {S : Set T.G} {height τ : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_remote : Γ.loss ^ (2400 * 𝔰.n ^ 2) < height) (hτ : τ ^ (800 * 𝔰.n ^ 2) = height⁻¹) :
    F.headDensity j p q * ∫⁻ x in S, F.formMajorant j p q W x ∂F.groupMeasure ≤
      V * τ ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
        F.shellNormalization W := by
  have τ_lt : τ < 1 := lt_of_pow_lt_pow_left' (800 * 𝔰.n ^ 2) <| by
    rw [hτ, one_pow, ENNReal.inv_lt_one]
    exact (one_le_pow₀ Γ.one_le_loss).trans_lt h_remote
  -- This inequality gives every active point a vector of depth at least `τ⁻²` after the head.
  have h_root : Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ τ ^ (400 * 𝔰.n ^ 2) * height := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
    calc (Γ.loss ^ (1200 * 𝔰.n ^ 2)) ^ 2
        = Γ.loss ^ (2400 * 𝔰.n ^ 2) := by ring
      _ ≤ τ ^ (800 * 𝔰.n ^ 2) * height * height := by
          rw [hτ, hS.inv_height_mul_height, one_mul]
          exact h_remote.le
      _ = (τ ^ (400 * 𝔰.n ^ 2) * height) ^ 2 := by ring
  refine hS.setLIntegral_le hW hj hq fun x hx ↦ ?_
  have h_deep : F.HasDeepVector j p q W x (τ ^ 2)⁻¹ := hS.hasDeepVector x hx τ τ_lt h_root
  grw [Γ.formMajorant_sq_le_of_hasDeepVector hW hj hp (hS.subset_positions hx) h_mass hV h_deep]
  exact le_of_eq (by ring)

/-- Let `S` be a shell of height `height` for `Γ` and `p`, `q`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be
heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1`
with `F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`, and `f x ^
2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` on `S`. Suppose also `e ≤ 1`
and `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q` times the integral of
`f` over `S` is at most `height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) *
F.shellNormalization W)`. -/
theorem Gauge.IsShell.setLIntegral_le_inv_height {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V) (he : e ≤ 1)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : ∀ x ∈ S,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
      height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W) := by
  have h_cancel : height⁻¹ * height = 1 := hS.inv_height_mul_height
  -- It suffices to find `g ≤ e` such that the integral has the bound with the gain
  -- `V * g ^ F.volumeExponent` and `g ^ (9 · 10⁷ n⁴) height ^ (1 + 10⁵ n²) ≤ Γ.loss ^ (29 · 10⁷
  -- n⁴)`.
  suffices h_split : ∃ g : ℝ≥0∞, g ≤ e ∧
      g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2) ≤
        Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) ∧
      F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤
        V * g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2) *
          F.shellNormalization W by
    obtain ⟨g, hg, h_pay, h_bound⟩ := h_split
    have h_exp : g ^ F.volumeExponent ≤ g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * e ^ r := by
      grw [pow_le_pow_right_of_le_one' (hg.trans he) hr, pow_add, ← hg]
    have h_scale : Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) ≤
        Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
    calc F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure
        = height⁻¹ * height * (F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure) := by
          rw [h_cancel, one_mul]
      _ ≤ height⁻¹ * (V * e ^ r *
            (g ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2) *
              Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3)) * F.shellNormalization W) := by
          grw [h_bound, h_exp]
          exact le_of_eq (by ring)
      _ ≤ height⁻¹ * (V * e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W) := by
          grw [h_pay, h_scale]
  obtain h_close | h_remote := le_or_gt height (Γ.loss ^ (2400 * 𝔰.n ^ 2))
  · -- Up to the height `Γ.loss ^ (2400 n²)` take `g = e`.
    refine ⟨e, le_rfl, ?_, hS.setLIntegral_le hW hj hq h_gain⟩
    grw [he, one_pow, one_mul, h_close, ← pow_mul]
    exact pow_le_pow_right₀ Γ.one_le_loss (by lia)
  -- Beyond it take the smaller of `e` and `τ = height ^ (-1 / (800 n²))`.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0∞, τ ^ (800 * 𝔰.n ^ 2) = height⁻¹ :=
    ⟨height⁻¹ ^ ((800 * 𝔰.n ^ 2 : ℕ) : ℝ)⁻¹, rpow_inv_natCast_pow (by positivity) _⟩
  refine ⟨min e τ, min_le_left e τ, ?_, ?_⟩
  · have h_exp : 800 * 𝔰.n ^ 2 * (112500 * 𝔰.n ^ 2) = 9 * 10 ^ 7 * 𝔰.n ^ 4 := by ring
    calc min e τ ^ (9 * 10 ^ 7 * 𝔰.n ^ 4) * height ^ (1 + 10 ^ 5 * 𝔰.n ^ 2)
        ≤ (τ ^ (800 * 𝔰.n ^ 2)) ^ (112500 * 𝔰.n ^ 2) * height ^ (112500 * 𝔰.n ^ 2) := by
          rw [← pow_mul, h_exp]
          gcongr
          · exact min_le_right e τ
          · exact hS.one_le_height
          · lia
      _ = 1 := by rw [hτ, ← mul_pow, h_cancel, one_pow]
      _ ≤ Γ.loss ^ (29 * 10 ^ 7 * 𝔰.n ^ 4) := one_le_pow₀ Γ.one_le_loss
  · obtain h_le | h_le := le_total e τ
    · rw [min_eq_left h_le]
      exact hS.setLIntegral_le hW hj hq h_gain
    · grw [min_eq_right h_le, lintegral_mono hf]
      exact hS.setLIntegral_formMajorant_le hW hj hp hq h_mass hV h_remote hτ

/-- **The sum over the shells.** Let each `S i` be a shell of height `2 ^ i` for the gauge `Γ` and
`p`, `q`. Let the `S i` cover the support of `f`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be heads of length
`j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1` with
`F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`. Suppose also that if
`e < 1`, then `f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` for
`x ∈ F.positions`. Let `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q`
times the integral of `f` over `T.G` is at most `V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
F.shellNormalization W`. -/
theorem Gauge.lintegral_le_of_shells {S : ℕ → Set T.G}
    (hS : ∀ i : ℕ, Γ.IsShell j p q W (S i) (2 ^ i)) (h_cover : f.support ⊆ ⋃ i : ℕ, S i)
    (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by
  have h_sum : ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ ≤ 2 := by
    simp [ENNReal.inv_pow, ENNReal.tsum_geometric]
  set B : ℝ≥0∞ := V * min 1 e ^ r * Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W with hB
  have h_shell (i : ℕ) :
      F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure ≤ (2 ^ i)⁻¹ * B := by
    have h_gain_min : ∀ x ∈ S i,
        f x ^ 2 ≤ (V * min 1 e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x := by
      intro x hx
      obtain he_lt | he_ge := lt_or_ge e 1
      · rw [min_eq_right he_lt.le]
        exact h_gain he_lt x ((hS i).subset_positions hx)
      · grw [min_eq_left he_ge, one_pow, mul_one, hf]
        exact Γ.formMajorant_sq_le_of_floorMassLe hW hj hp ((hS i).subset_positions hx) h_mass
    exact (hS i).setLIntegral_le_inv_height hW hj hp hq h_mass hV (min_le_left 1 e) hf h_gain_min hr
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      = F.headDensity j p q * ∫⁻ x in ⋃ i, S i, f x ∂F.groupMeasure := by
        rw [setLIntegral_eq_of_support_subset h_cover]
    _ ≤ ∑' i : ℕ, F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure := by
        grw [lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ ∑' i : ℕ, (2 ^ i)⁻¹ * B := ENNReal.tsum_le_tsum h_shell
    _ ≤ Γ.loss ^ (10 ^ 8 * 𝔰.n ^ 4) * B := by
        have h_two : (2 : ℝ≥0∞) ≤ Γ.loss ^ (10 ^ 8 * 𝔰.n ^ 4) :=
          Γ.two_le_loss.trans (le_self_pow₀ Γ.one_le_loss (by positivity))
        grw [ENNReal.tsum_mul_right, h_sum, h_two]
    _ = V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by
        rw [hB]
        ring

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealShells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.RealPlaceSizes end GRHReadable.New.Floors.RealPlaceSizes
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cut Bessel functions at ℂ: integration of the local estimates over shells

This file integrates pointwise local estimates for Bessel functions at the place ℂ over the group.
Every position lies in a dyadic shell, and the positions outside the position ball at a scale are
the remote positions. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place. The results are the absolute convergence of the forms, an
integrated bound, and a bound for the form of each floor.

Throughout k = card κ and n = ϱ + 1 (`New.Shape.n`), as in the exponents.
`New.Floors.RealPlaceSizes.complexData` is the place datum at ℂ: box ‖x‖ ≤ ρ, Haar measure
`New.Floors.PlaceData.groupMeasure`. `New.Floors.RealPlaceSizes.gauge` measures sizes by powers of
L. A list p is a head of length j (`New.Floors.Size.IsHead`) if the inverses of p₀ ⋯ p_{l-1}, l ≤ j,
have modulus at most L. `New.Floors.PlaceData.floorForm` is the form of floor j.
`New.Floors.PlaceData.formIntegrandL1Norm` and `New.Floors.PlaceData.formMajorant` bound its
integrand at a position x. `New.Floors.Gauge.weightedSquareProduct` is the weighted product of norms
that their squares are compared to.

## Main definitions and results

* `New.Floors.IsCutBessel`: the cut, at size ρ, of a normalised Bessel function (`New.IsCutPair`) of
  irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.lintegral_formMajorant_ne_top`: the forms converge absolutely.
* `New.Floors.IsCutBessel.norm_floorForm_le`: a local bound with gain (π / |y|) ^ (2 (k - 5)) gives
  a bound for the form.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.IsCutPair`: Two Bessel functions, full and cut (`New.FullOrCut.select`), with base b and
  degree f. The cut one vanishes where `New.besselLength` exceeds b ^ (6 n + 2), n = ϱ + 1. Their L²
  distance is at most b ^ (-r³ f) √(card I), and f also sets their decay.
* `New.Floors.RealPlaceSizes`: The box radius is ρ = b ^ (6 n + 2) ≥ 8 r with b ≥ 2, the exponent
  s > 10⁹ n³ is fixed by k = s + 3 n + 6, and k ≥ n⁷, ϱ ≥ 10⁸.
* `New.headWeight`: The product of max(1, |δ|⁻¹) ^ K over the products δ = p₀ ⋯ p_l, l < j, if these
  have modulus at most R, and 0 otherwise. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.Floors.PlaceData.IsNear`: g is near at j if the coset `partialUnitriangularGroup j` · g meets
  the box. The frame is (e₀, …, e_{ϱ-1}, z), where e_a, e*_a are the hyperbolic pairs of basis
  vectors, and `New.Shape.top` is the position of z. `New.realFrameGram` x is the matrix of the
  products h(f_a, x f_b) of the frame vectors f_a; its entries are the frame entries of x.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.Floors.PlaceData.headDensity`: A product of powers of |p_a q_a|,
  a < j. A normalised integral is an integral over G₁ times this density and
  `New.Floors.IsCutBessel.formConst`.
-/

noncomputable section

namespace New.Floors

section ComplexShells

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors.Size _root_.Fintype _root_.Real _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Shape _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.Gauge _root_.GRHReadable.New.Floors.RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

/-! ### Cut Bessel functions and their gauges -/

namespace IsCutBessel

section

/-- The exponent `s` is at least `10 ^ 10 * 𝔰.n ^ 4`, since the hypotheses carried by `hF` give
`s + 3 𝔰.n + 6 ≥ 𝔰.n ^ 7` and `𝔰.n > 10 ^ 8`. -/
lemma mul_pow_four_le_s (hF : IsCutBessel F rep ρ s b F₀ f) : 10 ^ 10 * 𝔰.n ^ 4 ≤ s := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  simp only [hF.k_eq, Shape.n, hN] at hK ⊢
  lia

/-- The exponent in the weight of the place datum at ℂ is `s`, since `k = s + 3 n + 6`. -/
lemma volumeExponent_eq (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.volumeExponent = s := by
  simp [PlaceData.volumeExponent, PlaceData.blockRank, hF.k_eq]

end

/-- For a cut Bessel function `F`, the integral `pairingNormSq` of `|⟪F x, F y⟫| ^ 2` over two
points of the quotient by the Bessel unipotent group is at most λ² · card I, where λ = `haarRatio`
is the ratio of the two Haar measures. -/
lemma pairingNormSq_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.pairingNormSq F ≤ hF.haarRatio ^ 2 * card I := by
  -- The integral over `y` is at most `haarRatio * ‖F x‖ ^ 2`, as `∫ F ⊗ F^* ≤ 1` on the quotient.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have h_meas : Measurable fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := h_cut.stronglyMeasurable.enorm.pow_const 2
  have h_inv : besselU.FixesLeft fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := fun u hu g ↦ by
    simp [h_cut.map_unipotent_mul u hu, enorm_smul, ← ofReal_norm (wave _)]
  set μ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0
  -- `h_unfold` turns integrals of invariant functions against `quotientMeasureFrom 0` into
  -- `haarRatio` times integrals over the quotient.
  obtain ⟨-, -, h_unfold, -⟩ := hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  have h_norm : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * card I := by
    have h_quot : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_cut_le
    grw [h_unfold _ h_meas h_inv, h_quot]
  have h_inner (v : EuclideanSpace ℂ I) :
      ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * ‖v‖ₑ ^ 2 := by
    have h_meas_inner : Measurable fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := by fun_prop
    have h_inv_inner : besselU.FixesLeft fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := fun u hu g ↦ by
      simp [h_cut.map_unipotent_mul u hu, enorm_mul, ← ofReal_norm (wave _)]
    have h_quot : ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 :=
      hF.toIsCutPair.lintegral_sq_inner_cut_le hF.irreducible v
    grw [h_unfold _ h_meas_inner h_inv_inner, h_quot]
  calc hF.complexData.pairingNormSq F ≤ ∫⁻ x, hF.haarRatio * ‖F x‖ₑ ^ 2 ∂μ :=
        lintegral_mono fun x ↦ h_inner (F x)
    _ = hF.haarRatio * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := lintegral_const_mul _ h_meas
    _ ≤ hF.haarRatio ^ 2 * card I := by grw [h_norm, sq, mul_assoc]

/-! ### Support of the forms -/

/-! ### Deep vectors and dyadic shells -/

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size
`L ≥ ρ`, and `x` not in the position ball at a scale `T ≥ L ^ (11 n)`. Suppose `⟪F y, F (y x)⟫ ≠ 0`
and that `w_p⁻¹ y` and `w_q⁻¹ y x` are near at `j`, for the Weyl elements `weylElem j`. Then some
e_a, `a ≥ j`, has `realDepth` at least `T ^ 2`: the infimum of the sum of the squared lengths at `y`
and at `y x`, modulo the e_b with `b < a`, of the vectors ζ orthogonal to these e_b with h(e_a,
ζ) = 1. -/
lemma exists_sq_le_realDepth (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) {x y : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T)
    (hy : inner ℂ (F y) (F (y * x)) ≠ 0)
    (near_p : hF.complexData.IsNear j ((FloorGroups.weylElem j p)⁻¹ * y))
    (near_q : hF.complexData.IsNear j ((FloorGroups.weylElem j q)⁻¹ * (y * x))) :
    ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) := by
  -- Otherwise `T⁻¹` lies in each of the discs 𝔡_a = `stableProducts a y x`, `a ≥ j`, and
  -- `hasMatrixSize_sub_one_of_stableProducts`, in the gauge of size `T`, puts `x` in the position
  -- ball.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have one_le_L : 1 ≤ L := by linarith [hF.four_le]
  have pow_le (a : ℕ) (ha : a ≤ 11 * 𝔰.n) : L ^ a ≤ T := (pow_le_pow_right₀ one_le_L ha).trans hT
  have L_le : L ≤ T := by simpa using pow_le 1 (by lia)
  have T_pos : 0 < T := by linarith
  let Γ : Gauge hF.complexData := hF.gauge (hL.trans L_le)
  by_contra! h_shallow
  obtain ⟨u, hu, u_box⟩ := h_cut.exists_mul_mem_box (x := y) fun h ↦ hy (by simp [h])
  obtain ⟨v, hv, v_box⟩ := h_cut.exists_mul_mem_box (x := y * x) fun h ↦ hy (by simp [h])
  have h_level : ↑hF.complexData.levelUnit⁻¹ ∈ (hF.gauge hL).ofSize 1 := by
    simpa [hF.mem_ofSize_gauge] using one_le_L
  have h_subset : (hF.gauge hL).ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1 := fun c hc ↦ by
    simpa [Γ, hF.mem_ofSize_gauge] using
      ((hF.mem_ofSize_gauge hL).1 hc).trans (pow_le (10 * 𝔰.n) (by lia))
  have h_diff : Γ.HasMatrixSize 2
      (hF.complexData.levelUnit⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) := by
    simpa using (Γ.hasMatrixSize_boxSet v_box).sub (Γ.hasMatrixSize_boxSet u_box)
  have h_disc (a : Fin 𝔰.ϱ) (ha : j ≤ a) :
      ∃ c : ℂˣ, ↑c ∈ hF.complexData.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    refine ⟨(Units.mk0 (T : ℂ) (by simpa using T_pos.ne'))⁻¹, ?_,
      by simp [Γ, hF.mem_ofSize_gauge, abs_of_pos T_pos]⟩
    simpa [hF.stableProducts_eq, inv_mul_lt_one₀ (pow_pos T_pos 2)] using h_shallow a ha
  have h_size : Γ.HasMatrixSize (99 * 𝔰.n) (hF.complexData.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts (hF.gauge hL) hj hp hq (fun _ ↦ h_level)
      (fun _ ↦ h_subset) ⟨u, hu, v, hv, u_box, v_box, h_diff⟩ near_p near_q h_disc
  exact hx fun a c ↦ by simpa [Γ, hF.mem_ofSize_gauge] using h_size a c

/-- Far means deep at a real place. Let `F` be a cut Bessel function and `p`, `q` heads of length
`j ≤ ϱ` for the gauge of size `L`. A point `y` is active if `⟪F y, F (y x)⟫ ≠ 0` and `w_p⁻¹ y`,
`w_q⁻¹ y x` are near at `j`. If `x` is not in `positionBall` at a scale `T ≥ L ^ (11 n)` and
`T⁻¹ ≤ τ / 2`, then every active point has a vector e_a, `a ≥ j`, whose depth, the inverse area of
the disc `stableProducts a`, is at least `τ⁻²`. -/
lemma hasDeepVector_of_notMem (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T τ : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) (hτ : T⁻¹ ≤ τ / 2) {x : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T) :
    hF.complexData.HasDeepVector j p q F x (.ofReal τ ^ 2)⁻¹ := by
  rintro y ⟨hy, near_p, near_q⟩
  obtain ⟨a, ha, h_depth⟩ : ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ T ^ 2 ≤ realDepth a y (y * x) :=
    hF.exists_sq_le_realDepth hj hp hq hT hx hy near_p near_q
  have T_pos : 0 < T := (pow_pos (by linarith [hF.four_le]) _).trans_le hT
  have τ_pos : 0 < τ := by linarith [inv_pos.2 T_pos]
  have h_le : (τ ^ 2)⁻¹ ≤ realDepth a y (y * x) / π :=
    calc (τ ^ 2)⁻¹ ≤ ((2 * T⁻¹) ^ 2)⁻¹ := by
          gcongr
          linarith
      _ = T ^ 2 / 4 := by field
      _ ≤ realDepth a y (y * x) / π := div_le_div₀ realDepth_nonneg h_depth pi_pos pi_le_four
  refine ⟨a, ha, ?_⟩
  grw [hF.depth_eq, ← h_le, ← ofReal_pow τ_pos.le, ofReal_inv_of_pos (by positivity)]

/-- Let `F` be a cut Bessel function of box radius `ρ` and `j ≤ ϱ`. For every `g`, the set of `σ`
with `σ g` near at `j + 1` (`New.Floors.PlaceData.IsNear`) has measure at most
`(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the measure `floorMeasure j` of floor `j`. This is `FloorMassLe`
for the weight `1`. -/
lemma floorMassLe (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    hF.complexData.FloorMassLe j (.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n))) 1 := by
  intro g
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have h_volume : (ρ ^ 24) ^ (𝔰.k - 5) ≤ (π * ρ ^ 24) ^ 𝔰.k := by
    grw [← one_le_two.trans two_le_pi, one_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ one_le_ρ) (by lia)
  -- The bound of `floorMassLe_one` in the gauge of size `ρ`, whose `loss` is `ρ ^ 2`.
  have h_real : (ρ ^ 2) ^ (99 * 𝔰.n * 13) * ((ρ ^ 2) ^ 12) ^ (𝔰.k - 5) ≤
      (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) :=
    calc _ = (ρ ^ 24) ^ (𝔰.k - 5) * ρ ^ (2574 * 𝔰.n) := by ring
      _ ≤ _ := by
        gcongr
        lia
  grw [(hF.gauge le_rfl).floorMassLe_one ⟨j, by lia⟩ g, volume_ofSize_le]
  simpa (disch := finiteness) [RealPlaceSizes.gauge, ← toReal_le_toReal, PlaceData.blockRank,
    Nat.sub_sub] using h_real

/-- The bound `(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the mass of a floor is at least 1. -/
lemma one_le_massBound (hF : IsCutBessel F rep ρ s b F₀ f) :
    1 ≤ ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)) := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  exact one_le_ofReal.2 (by bound)

/-- Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
whose `loss` is L². The dyadic shell of index `i` is a shell of height H = `2 ^ i` for this gauge.
It is covered by the positions `x` with `x - 1` of size 1 for at most 2 H ^ (9 n) gauges of loss at
most L² H². If σ < 1 and L ^ (2400 n²) ≤ σ ^ (400 n²) H, then at each of its positions every active
point has a vector e_a, `a ≥ j`, of depth at least σ⁻². -/
lemma isShell_dyadicShell [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (i : ℕ) :
    (hF.gauge hL).IsShell j p q F (dyadicShell 𝔰 i) (2 ^ i) := by
  have two_le_L : 2 ≤ L := by linarith [hF.four_le]
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  refine ⟨one_le_pow₀ one_le_two, by finiteness, ?_, fun x hx σ hσ_lt hσ ↦ ?_⟩
  · -- One gauge, of size `L * 2 ^ i`, covers the shell.
    have ρ_le : ρ ≤ L * 2 ^ i :=
      hL.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    have h_cover : dyadicShell 𝔰 i ⊆ (hF.gauge ρ_le).positionsOfSize := by
      rintro x ⟨h_bound, -⟩
      refine ⟨Set.mem_univ x, fun a c ↦ ?_⟩
      simpa [hF.mem_ofSize_gauge] using
        (h_bound a c).trans (le_mul_of_one_le_left (by positivity) one_le_L)
    have h_scale : (hF.gauge ρ_le).loss ≤ (hF.gauge hL).loss * (2 ^ i) ^ 2 := by
      simp [RealPlaceSizes.gauge, ofReal_mul (zero_le_one.trans one_le_L), mul_pow]
    refine ⟨{hF.gauge ρ_le}, ?_, by simpa using h_cover, by simpa using h_scale⟩
    simpa using one_le_mul one_le_two (one_le_pow₀ (one_le_pow₀ one_le_two))
  -- Pass to real numbers: `L ^ (2400 n²) ≤ τ ^ (400 n²) 2 ^ i` with `0 < τ < 1`.
  lift σ to NNReal using hσ_lt.ne_top with τ
  have τ_lt : (τ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have h_real : L ^ (2400 * 𝔰.n ^ 2) ≤ (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i :=
    calc L ^ (2400 * 𝔰.n ^ 2) = ((hF.gauge hL).loss ^ (1200 * 𝔰.n ^ 2)).toReal := by
          simp [RealPlaceSizes.gauge, ← pow_mul, zero_le_one.trans one_le_L, ← mul_assoc]
      _ ≤ ((τ : ℝ≥0∞) ^ (400 * 𝔰.n ^ 2) * 2 ^ i).toReal := toReal_mono (by finiteness) hσ
      _ = (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i := by simp
  have τ_pos : (0 : ℝ) < τ := τ.coe_nonneg.lt_of_ne fun h_zero ↦ by
    rw [← h_zero, zero_pow (by positivity), zero_mul] at h_real
    exact h_real.not_gt (by positivity)
  -- The position `x` is not in the position ball at the scale `T = L ^ (11 n + 1) / τ`.
  let T : ℝ := L ^ (11 * 𝔰.n + 1) / τ
  have h_scale : L ^ (11 * 𝔰.n + 1) ≤ T := le_div_self (by positivity) τ_pos τ_lt.le
  have h_far : x ∉ positionBall 𝔰 T :=
    notMem_positionBall_of_mem_dyadicShell hx ((one_le_pow₀ one_le_L).trans h_scale)
      (two_mul_div_pow_le_of_pow_le (by lia) two_le_L τ_pos τ_lt.le h_real)
  have h_radius : T⁻¹ ≤ τ / 2 := by
    rw [inv_div]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have pow_le : L ^ (11 * 𝔰.n) ≤ T := (pow_le_pow_right₀ one_le_L (by lia)).trans h_scale
  simpa only [ofReal_coe_nnreal] using hF.hasDeepVector_of_notMem hj hp hq pow_le h_radius h_far

/-! ### Summation over the shells -/

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
and `1 ≤ t`. Let `φ` lie below the majorant of the form of floor `j` and, if `1 < t`, have a square
at most `((π ρ ^ 24) ^ k ρ ^ (9999 n) / t ^ s) ^ 2` times the product of norms. Then the normalised
integral of `φ`, times the dimension `card I` of the value space, is at most `scaledVolumeRatio * L
^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_lintegral_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) {φ : 𝔰.G₁ → ℝ≥0∞}
    (hφ_le : φ ≤ hF.complexData.formMajorant j p q F)
    (hφ_gain : 1 < t → ∀ x : 𝔰.G₁, φ x ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x) :
    card I * (‖(hF.formConst : ℂ)‖ₑ *
        (hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure)) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- Sum over the dyadic shells with the mass bound `V`, the gain `t⁻¹` and `r = s - 10 ^ 8 n ^ 4`.
  obtain ⟨one_le_ρ, one_le_L⟩ : 1 ≤ ρ ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -⟩ :=
    hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s = 10 ^ 8 * 𝔰.n ^ 4 + r :=
    exists_add_of_le ((by lia : 10 ^ 8 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4).trans hF.mul_pow_four_le_s)
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  have h_cover : φ.support ⊆ ⋃ i, dyadicShell 𝔰 i := fun x _ ↦
    Set.mem_iUnion.2 (exists_mem_dyadicShell x)
  have h_gain (h_lt : ENNReal.ofReal t⁻¹ < 1) (x : 𝔰.G₁) (_ : x ∈ hF.complexData.positions) :
      φ x ^ 2 ≤ (.ofReal V * .ofReal t⁻¹ ^ hF.complexData.volumeExponent) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    rw [hF.volumeExponent_eq, ← ofReal_pow (by positivity), ← ofReal_mul (by positivity), inv_pow]
    exact hφ_gain ((inv_lt_one₀ (by positivity)).1 (ofReal_lt_one.1 h_lt)) x
  have r_le : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ hF.complexData.volumeExponent := by
    rw [hF.volumeExponent_eq]
    lia
  have h_shells : hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure ≤
      .ofReal V * min 1 (.ofReal t⁻¹) ^ r * (hF.gauge hL).loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
        hF.complexData.shellNormalization F :=
    (hF.gauge hL).lintegral_le_of_shells (hF.isShell_dyadicShell hj hp hq) h_cover
      hF.isCut_complexData hj hp hq (hF.floorMassLe hj) hF.one_le_massBound hφ_le h_gain r_le
  -- At the place ℂ the level is `1`, `kernelBound` is `π ^ 2` and the `loss` is `L ^ 2`.
  have unit_le : hF.complexData.shellNormalization F ≤
      .ofReal (π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ))) * (hF.haarRatio ^ 2 * card I) := by
    grw [shellNormalization, hF.pairingNormSq_le]
    simp [floorModulus, PlaceData.blockRank, Nat.sub_sub, ← pow_mul, pi_pos.le]
  have scale_eq : (hF.gauge hL).loss = .ofReal L ^ 2 := by simp [RealPlaceSizes.gauge]
  grw [h_shells, min_le_right, unit_le, scale_eq]
  -- `haarRatio`, `card I` and the volumes cancel: it remains to compare powers of `π`, `ρ` and `L`.
  suffices h_powers :
      π ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
          π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ)) ≤
        π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) by
    have t_pow : t ^ s = t ^ (10 ^ 8 * 𝔰.n ^ 4) * t ^ r := by rw [← pow_add, ← hr]
    rw [t_pow]
    simpa (disch := finiteness) [V, ← toReal_le_toReal, toReal_ne_zero, ratio_ne_zero,
      ratio_ne_top, formConst, scaledVolumeRatio, volU, field, mul_pow, ← pow_mul, abs_of_nonneg]
      using h_powers
  calc
    _ ≤ π ^ 𝔰.k * L ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
        π ^ (2 * (𝔰.k * 𝔰.ϱ)) := by
      gcongr
      exact Nat.sub_le ..
    _ = π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (9999 * 𝔰.n + 2 * (400000000 * 𝔰.n ^ 4)) := by ring
    _ ≤ π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) := by
      gcongr
      have n_le : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow four_ne_zero 𝔰.n
      lia

/-- Absolute convergence: if `F` is a cut Bessel function (`hF`) and `j ≤ 𝔰.ϱ`, then the majorant
`formMajorant j p q F` of the form of floor `j` at the place datum `hF.complexData` has finite
integral over `(𝔰.middleGram 1).G` against `hF.complexData.groupMeasure`. -/
lemma lintegral_formMajorant_ne_top [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : (𝔰.middleGram (1 : ℂ)).G,
      hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure ≠ ∞ := by
  -- `formConst_mul_lintegral_le` with `t = 1` gives a finite bound for a nonzero multiple of it.
  obtain ⟨L, hL, hp, hq, -⟩ := hF.exists_gauge_isHead j p q 0
  have h_finite : card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure)) ≠ ∞ :=
    ne_top_of_le_ne_top ofReal_ne_top
      (hF.formConst_mul_lintegral_le hj hp hq le_rfl le_rfl fun h ↦ absurd h (lt_irrefl 1))
  have h_factor : card I * ‖(hF.formConst : ℂ)‖ₑ * hF.complexData.headDensity j p q ≠ 0 := by
    simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt,
      haarRatio_ne_zero_and_groupMeasure_eq_smul]
  intro h_top
  rw [h_top, ← mul_assoc, ← mul_assoc, ENNReal.mul_top h_factor] at h_finite
  exact h_finite rfl

end IsCutBessel

end ComplexShells

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealBandLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.IsCutBessel end GRHReadable.New.Floors.IsCutBessel
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions

This file defines the normalized cell integral Ξ at the chart of the top floor, proves that it is
continuous, and gives the descent from each floor to the one below. It bounds the mass on the bottom
floor by the position ball and remote positions, and proves decay in the frequency and for unequal
last entries. At the end, a cut Bessel function `F` of a Bessel function `W` satisfies the local
bounds `New.HasLocalBounds` read by the sieve, given bounds on the matrix coefficient of `W` and on
volumes of balls. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place.

`New.HasLocalBounds` asks for a system of forms `New.SieveSystem` on floors `0, …, ϱ + 1`, each
below the top an integral of the next one.

Throughout `F` is the cut of the Bessel function `W`, n = ϱ + 1, k = card κ and r is the rank of G₁.

## Main definitions and results

* `New.Floors.IsCutBessel.norm_floorForm_zero_le`: the mass at a real place, by the position ball
  and remote positions.
* `New.Floors.IsCutBessel.norm_floorForm_wave_le`, `New.Floors.IsCutBessel.norm_floorForm_heads_le`:
  decay in the frequency and for unequal last entries.
* `New.Floors.exists_hasLocalBounds_of_isCutBessel`: the local bounds.

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1. `New.Shape.Form.besselU`: The
  unipotent group 𝖴 of block upper unitriangular elements with middle block 1.
  `New.besselQuotMeasure` computes integrals over 𝖴∖G₁. The frame is (e₀, …, e_{ϱ-1}, z), where e_a,
  e*_a are the hyperbolic pairs of basis vectors, and `New.Shape.top` is the position of z.
  `New.realFrameGram` x is the matrix of the products h(f_a, x f_b) of the frame vectors f_a; its
  entries are the frame entries of x.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.wave`: The character c ↦ exp (c - c̄) of ℂ. `New.unitOrOne`: c as a unit if c ≠ 0, and 1
  otherwise.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `New.Floors.IsCutBessel` (in `New.Spanning.Frames.RealShells`): the cut, at size ρ, of a
  normalised Bessel function of irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.formConst` (in `New.Spanning.Frames.RealShells`): the normalising constant
  vol U(k) / vol U(r) / (λ · card I)² of the forms.

## Relation to the literature

The estimates supply the local bounds of the Bessel systems built in
`New.Spanning.Bessel.FillingData`.
-/

noncomputable section

namespace New.Floors

/-!
## The normalized cell integral Ξ and the top floor
-/

section BandLimits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fintype _root_.GRHReadable.New.RealPlace _root_.Real _root_.ENNReal _root_.InnerProductSpace _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.IsCutBessel _root_.GRHReadable.Function _root_.Function _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Gauge

variable {𝔰 : Shape} {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {ρ b : ℝ} {f : ℕ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}

/-- The integrand `partialCorrelationProduct` above the top floor ϱ, for a cut Bessel function `F`,
the Weyl elements w_p, w_q = `weylElem ϱ p`, `weylElem ϱ q` and `σ` fixing the hyperbolic basis
vectors, is ⟪F y, F (y x)⟫ ⟪F (σ⁻¹ w_q⁻¹ y x), F (σ⁻¹ w_p⁻¹ y)⟫ at the position `x` and the point
`y`. -/
lemma IsCutBessel.partialCorrelationProduct_top_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (x y : (𝔰.middleGram (1 : ℂ)).G) :
    hF.complexData.partialCorrelationProduct (𝔰.ϱ + 1) F x ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
        (weylElem 𝔰.ϱ p * σ) y =
      ⟪F y, F (y * x)⟫_ℂ *
        ⟪F (σ⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * (y * x)), F (σ⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by
  -- The partial correlations are averages over U(κ) of inner products, which U(κ) keeps.
  have average_eq (d u v : (𝔰.middleGram (1 : ℂ)).G) :
      hF.complexData.partialCorrelation (𝔰.ϱ + 1) (frameCorrelation F d) u v =
        ∫ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪F (embedH k * u), F (d * (embedH k * v))⟫_ℂ := by
    simp (disch := fun_prop) [descConv, integral_map, partialCorrelation]
  simp only [partialCorrelationProduct, average_eq]
  simp [mul_assoc, hF.inner_embedH_mul, embedH_mem_floorGroup, weylElem_mul_left_comm, hσ]

/-!
## The mass on the bottom floor, decay, and the local bounds
-/

/-- For a cut Bessel function `F` (`IsCutBessel F rep ρ s b W f`), the rank `𝔰.r` = 2ϱ + k + 1 of G₁
equals `s + 5 * 𝔰.n + 5`. This follows from `k = s + 3 n + 6`. -/
lemma IsCutBessel.r_eq_add (hF : IsCutBessel F rep ρ s b W f) : 𝔰.r = s + 5 * 𝔰.n + 5 := by
  rw [show 𝔰.r = 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ) by simp, hF.k_eq]
  lia

variable [Nonempty I]

/-- Let `F` be a cut Bessel function (`IsCutBessel`) and `i < ϱ`. Replace the entries of `p` and `q`
at position `i` by the common unit `unitOrOne c`, which is 1 at c = 0. Then the integral over c of
`wave (ξ * c)` times the normalised form of floor `i + 1` converges. It equals the normalised form
of floor `i` with the weight x ↦ `wave (ξ * (realFrameGram x).diag i)`. A normalised form is
`formConst` times `floorForm`, and that of floor `i + 1` has weight 1. Here ϱ is the number of
hyperbolic planes. -/
lemma IsCutBessel.integrable_and_integral_wave_mul_floorForm_succ (hF : IsCutBessel F rep ρ s b W f)
    {i : ℕ} (hi : i < 𝔰.ϱ) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) * (hF.formConst *
      hF.complexData.floorForm (i + 1) (update p i (unitOrOne c)) (update q i (unitOrOne c)) F 1)
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst * hF.complexData.floorForm i p q F
      fun x : 𝔰.G₁ ↦ wave (ξ * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_lt hi⟩) :=
  hF.gauge.integral_psi_mul_floorForm_succ hF.isCut_complexData ⟨i, hi⟩ hF.formConst ξ
    (hF.lintegral_formMajorant_ne_top hi.le)

end BandLimits

end New.Floors

end
end GRHReadable
end


