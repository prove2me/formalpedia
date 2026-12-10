-- Prove2me | Definitions.hex_d2.hex_a0.Def_GRHReadableT091
-- name    : GRHReadableT091
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:29:07.173529+00:00
-- url     : https://prove2.me/theorems/d2a09a74-a327-568f-9a9c-43cd150389ad
-- title:
--   Definitions bundle GRHReadableT091 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 124 declarations of that development: 27 definitions, 3 inductive types or structures, 3 instances and 91 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.SignFrame`, `GRHReadable.New.DiscreteSeries.frameEquiv`, `GRHReadable.New.Exchange.IsAutFunction`, `GRHReadable.New.Exchange.IsBaseAdapted`, `GRHReadable.New.Exchange.LineIndex`, `GRHReadable.New.Exchange.SplitTameChar`, `GRHReadable.New.Exchange.adaptedHomBasis`, `GRHReadable.New.Exchange.closurePart`, `GRHReadable.New.Exchange.lineTermBasis`, `GRHReadable.New.Exchange.lineTermSplitting`, `GRHReadable.New.Exchange.planeModel`, `GRHReadable.New.Exchange.planeSplitting`, `GRHReadable.New.Exchange.removePlanes`, `GRHReadable.New.Exchange.residueAt`, `GRHReadable.New.Exchange.vacuumFactor`, `GRHReadable.New.HCParam.dsCoeffInFrame`, `GRHReadable.New.Modulus.reductionGL`, `GRHReadable.New.PairFock`, `GRHReadable.New.Rows.modulusResidue`, `GRHReadable.New.Space.Splitting.lineShift`, `GRHReadable.New.Space.diagonalSplitting`, `GRHReadable.New.Space.thetaStabilizer`, `GRHReadable.New.ThetaKernel.swap`, `GRHReadable.New.WeilData.upsilonU1`, `GRHReadable.New.pairChar`, `GRHReadable.New.pairHomInf`, `GRHReadable.New.pairTheta`, `GRHReadable.New.pairThetaKer`, `GRHReadable.New.pairWeil`, `GRHReadable.New.realPairWeil`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.SiegelWeil.SingularForms.CentreCoefficients`, `Lib.SiegelWeil.SingularForms.UnimodularCoefficients`, `Lib.SiegelWeil.Tower.LineTerms`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.DualPair.FiniteAction`, `Lib.Weil.DualPair.KernelDecay`, `Lib.Weil.DualPair.KernelLaws`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.DualPair.ShortIsotropicVectors`, `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.DualPair.WeilAction`, `Lib.Weil.MixedModel.AdaptedSplitting`, `Lib.Weil.MixedModel.Slices`, `Lib.Weil.MixedModel.ThetaInvariance`, `Lib.Weil.MixedModel.ZeroTerm`, `Lib.Weil.Periods.Grading`.
--
--   **Imports.** It imports the bundles `GRHReadableT076` and `GRHReadableT077` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111`, `GRHReadableT112`, `GRHReadableT113`, `GRHReadableT114`, `GRHReadableT115`, `GRHReadableT116`, `GRHReadableT117`, `GRHReadableT118`, `GRHReadableT124` and `GRHReadableT125`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

section RealConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.CompactlySupported _root_.Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

@[simp]
theorem Space.formRep_apply (k : Gf E n) (y : V.Form α) (g : G E s) :
    V.formRep α k y g = y (g * (1, k)) :=
  rfl

end New

end RealConvolution

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

section Petersson

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.InnerProductSpace

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ} {F F' : G E s → ℂ} {B : ℕ}

/-! ### Translation -/

@[simp]
theorem conj_petersson : conj (V.petersson F F') = V.petersson F' F := by
  simp [petersson, mul_comm, ← integral_conj]

/-! ### Forms of type `e` -/

end New.Space

end Petersson

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal

For hermitian spaces `S`, `T` (`New.Space`) of ranks `n`, `n'`, the `n' × n` matrices form a space
`Hom(S, T)`. The pair `(g, h)` acts on it by `x ↦ h x g⁻¹`. The Weil representation `New.Space.ω` of
that space restricts to the pair. Theta kernels are also built from a polynomial at the real places
and a function modulo an ideal at the finite places.

## Main definitions and results

* `New.Space.hom`, `New.G.onHom`: the space `Hom(S, T)` and the map `U(S) × U(T) → U(Hom(S, T))`.
* `New.pairWeil S T a b`: the representation of the pair, twisted by `a (det h) * b (det g)⁻¹`
  (`New.pairChar`), for characters `a, b` of `[U(1)]` (`New.AutChar`).
* `New.pairTheta`: the theta kernel, the theta functional `New.Space.θ` of
  `pairWeil S T a b (g, h) f`.
* `New.Modulus`: a non-zero ideal `𝔪` of `𝓞 E` such that no prime `w` divides it together with the
  complex conjugate of `w`; `New.Modulus.ResidueRing` is the finite ring `𝓞 E ⧸ 𝔪`,
  `New.Modulus.places` the set of primes dividing `𝔪` and `New.Modulus.reduction` a reduction map
  from `New.Ô E`.
* `New.modDatum`: the vector in the data space of `New.Space.hom S T` with real part `v`, with `Ψ`
  at the primes dividing `𝔪` (`New.Space.schrodingerOp`) and the vacuum elsewhere.
* `New.modKernel`: its theta kernel `New.pairTheta`, for `v` the Fock vector of a polynomial;
  `New.stdKernel`: this kernel for the standard characters `New.stdChar` of `S` and `T`.

Notions from other files:
* `New.Space`: a hermitian space over a CM field E with `CMType E` (a chosen embedding at each
  infinite place; it contains `NumberField E` and `IsCMField E`), with a point, given by a matrix J
  over E and x in GL_n(𝔸) with xᴴJx equal to diag(s), for a sign vector s, at the infinite places
  and 1 at the finite places; `𝒮 V` is the data space of such a space V, on which the Weil
  representation acts.
* `New.WeilData`: the fixed choices that the Weil representation needs, among them a splitting
  character `υ` of the ideles of E.
* `New.AutChar`: a continuous circle-valued character of U(1)(𝔸), the norm-one adeles of E, that is
  trivial on the elements coming from E.
* `New.Fock.polyVector`: the vector P(ζ(x)) exp(−|x|²/2) of the Fock space, for a polynomial P in
  the Fock coordinates ζ(x) of a real vector x.
* `New.Space.integrated`: the bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy over real vectors y, for
  v in the Fock space and f in 𝒮(V), with ϱ the Heisenberg representation on 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.MixedModel.ZeroTerm` and
`Lib.Adelic.Unitary.WeakApproximation` for sources.
-/

noncomputable section

namespace New

/-!
## The Weil representation and theta kernel of a pair of hermitian spaces

* `New.AutChar.spaceChar`: for a character `a` of `[U(1)]` and a rank `k`, the base change of `a`
  divided by the `k`-th power of the fixed splitting character `υ` of `New.WeilData`.
* `New.rankTwist`: the product of `a` with the `⌊n/2⌋`-th power of `υ` on norm-one ideles, for an
  index type of size `n`.
* `New.stdChar`: the standard character of a space, the power of `υ` on `[U(1)]` by the number
  of negative signs.
-/

section PairDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {m m' R : Type*}
  (a b : AutChar E)

/-! ### The space of homomorphisms -/

/-! ### Characters, the action of the pair and the theta kernel -/

/-- The restriction of υ to the norm-one ideles, as a character of U(1)(𝔸) trivial on the elements
coming from E. -/
def WeilData.upsilonU1 : AutChar E :=
  ⟨υ.1.comp ⟨Unitary.toUnits, Continuous.of_coeHom_comp (by fun_prop)⟩, fun _ hx ↦ υ.2 _ hx⟩

/-- For u in the norm-one adeles U(1)(𝔸) of the CM field E, the character `upsilonU1` takes the
value υ(u). Here υ is the splitting character contained in the Weil data on E, and u is viewed as an
idele. -/
lemma WeilData.upsilonU1_apply (u : unitary (𝔸 E)) :
    upsilonU1.val u = υ.val (Unitary.toUnits u) := rfl

/-- For characters a, b of [U(1)], the complex character (g, h) ↦ a(det h) b(det g)⁻¹ of
G(s) × G(s′). -/
def pairChar : G E s × G E s' →* ℂ :=
  Circle.coeHom.comp ((b⁻¹.1.toMonoidHom.comp G.det).coprod (a.1.toMonoidHom.comp G.det))

/-- The representation (g, h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) of the product of the two adelic
unitary groups on the data space of Hom(S, T). -/
def pairWeil : G E s × G E s' →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) where
  toFun p := pairChar a b p • (S.hom T).ω (G.onHom p)
  map_one' := by simp
  map_mul' := by simp [← smul_mul_smul]

/-- The theta kernel θ^{S,T}_{a,b}(f)(g, h) = θ(ω_{a,b}(g,h)f), for f in 𝒮(Hom(S,T)) and θ the
theta functional of Hom(S,T). -/
def pairTheta (f : 𝒮 (S.hom T)) (p : G E s × G E s') : ℂ := (S.hom T).θ (pairWeil S T a b p f)

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

section ModulusKernel

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Space

section

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

variable {E} (𝔪 : Modulus E)

namespace Modulus

/-- Only finitely many primes divide a modulus. -/
instance instFiniteElemFinPlacePlaces : Finite 𝔪.places := by
  simpa [places, dvd_iff_le] using (finite_factors 𝔪.ne_bot).to_subtype

end Modulus

end

end ModulusKernel

end New

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

namespace New.Modulus

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  [DecidableEq n] (𝔪 : Modulus E) (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E)

/-! ### Reduction modulo `𝔪` and the generator of its kernel -/

lemma generator_apply_of_notMem {w : FinPlace E} (hw : w ∉ 𝔪.places) : 𝔪.generator.val w = 1 :=
  𝔪.isGenerator_generator.apply_of_notMem w hw

/-! ### Lifting functions modulo `𝔪` -/

end

/-! ### The primitive character modulo `𝔪` -/

end New.Modulus

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

section PairRationalMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker

namespace New.Space

variable {E : Type*} [Field E] [CMType E]

/-- Let `E` be a CM number field with a chosen embedding at each infinite place (`CMType E` contains
`NumberField E` and `IsCMField E`), and `V`, `T` hermitian spaces over `E` with points x_V, x_T
(the adelic matrices `V.x`, `T.x`). For matrices A, B over E, read adelically by `toAdele`, the
inverse of the point of Hom(V,T) times A ⊗ Bᵀ is (x_T⁻¹A) ⊗ (Bx_V)ᵀ. -/
lemma hom_point_inv_mul_kronecker {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {V : Space E n s} (T : Space E n' s')
    {m m' : Type*} (A : Matrix n' m' E) (B : Matrix m n E) :
    (V.hom T).x⁻¹.val * (A ⊗ₖ Bᵀ).map toAdele =
      (T.x⁻¹.val * A.map toAdele) ⊗ₖ (B.map toAdele * V.x.val)ᵀ := by
  simp [hom, map_kronecker, transpose_map, ← mul_kronecker_mul]

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}

/-- The Gram matrix of a hermitian space is invertible. -/
noncomputable instance instInvertibleMatrixJ : Invertible V.J := V.isUnit_J.invertible

end New.Space

end PairRationalMaps

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

namespace New

/-!
## Smooth forms for a group with rational points

Smooth forms for a group `G` with rational points `e : Γ →* G` and a representation `ρ` of `Γ` on
`V`.
-/

/-!
## Algebraic forms and a p-adic gauge of their values

The spaces of algebraic modular forms on the definite unitary group of the sum of `n` norms
(`New.stdSpace`), and the measure of their `p`-adic integrality.

* `New.weylGauge`: the largest `p`-adic size of a coordinate of the translate of a value `ξ` by
  the inverse of a finite adelic point `g`.

Values are coordinate vectors indexed by `New.WeylIndex`, on which matrices over any commutative
ring act by `New.weylRep`.
-/

/-!
## From algebraic forms to functions on the adelic points

* `New.algFormCoeff`, `New.ofAlgForm`: the scalar function on all adelic points of a form.
-/

/-!
## The invariant pairing of smooth algebraic forms

Here V is a definite hermitian space (`New.Space` with all signs 1), and Γ is the image of the
rational unitary group in G_f under `New.Space.embFin`. A weight κ of type `New.Weight` is a pair:
κ.1 counts the columns of each height and κ.2 gives the powers of the determinant.

* `New.Space.forms`: the functions on G_f fixed by an open subgroup under right translation that
  transform on the left by the weight κ representation `New.Space.weightRep`.
* `New.Space.formTranslation`: the action of G_f on forms by right translation.

`New.classIntegral` is the integral over Γ\G_f normalised by vol K₀ = 1, with K₀ = `New.stdLevel`.
-/

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

variable {V κ} {σ : ℂ →+* ℂ} {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}

/-- For forms φ and ψ of weight κ = (κ.1, κ.2) (column counts and determinant powers) on the
definite space V, and B invariant under `New.Space.weightRep`, the function g ↦ B(φ(g), ψ(g)) is
left invariant under the group `V.Γf` of rational points and fixed by an open subgroup under right
translation, so that `New.classIntegral` applies to it. -/
@[local simp]
lemma pairing_mem_smoothInvariants
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (φ ψ : V.forms κ) :
    (fun g : Gf E n ↦ B (φ.val g) (ψ.val g)) ∈ smoothInvariants V.Γf := by
  obtain ⟨φ, hφ_smooth, hφ_equivariant⟩ := φ
  obtain ⟨ψ, hψ_smooth, hψ_equivariant⟩ := ψ
  refine ⟨Set.forall_mem_range.2 ?_, ?_⟩
  · -- Both forms transform under `V.weightRep`, which preserves `B`.
    show ∀ (γ : U V.J) (g : Gf E n), B (φ (V.embFin γ * g)) (ψ (V.embFin γ * g)) = B (φ g) (ψ g)
    simp [hφ_equivariant _, hψ_equivariant _, hB]
  · -- The pairing is fixed by every translation that fixes both forms.
    have h_open : (rightStabilizer φ ⊓ rightStabilizer ψ).IsOpen := .inter hφ_smooth hψ_smooth
    exact Subgroup.isOpen_mono (fun k hk g ↦ by simp only [hk.1 g, hk.2 g]) h_open

end SmoothFormPairing

end New

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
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

section SplittingCharOnU1

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.Complex _root_.OneMemClass

namespace New

variable {E : Type*} [Field E] [CMType E]
  {w : FinPlace E} {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-! ### Base change at local units -/

namespace WeilData

variable [WeilData E]

/-! ### The splitting character on U(1) -/

/-- The base change x ↦ υ(x/x̄) of the restriction of the splitting character υ to U(1)(𝔸)
equals the Hecke character υ². -/
@[simp]
lemma baseChange_upsilonU1 : upsilonU1.baseChange = υ (E := E) ^ 2 := by
  -- `υ (x / x̄) = υ x ^ 2`, since `υ x̄ = (υ x)⁻¹`.
  ext x : 2
  have h_div : Unitary.toUnits (divStar x) = x / star x := by aesop
  change upsilonU1.val (divStar x) = υ.val x ^ 2
  rw [upsilonU1_apply, h_div, map_div, υ_star, div_inv_eq_mul, sq]

end WeilData

end New

end SplittingCharOnU1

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

/-- A character ν (`character`) of [U(1)] of weight e, with e(v) > 0 for every v, and with tame part
ψ (`tamePart`) non-trivial exactly on a non-empty finite set S (`ramifiedPlaces`) of places disjoint
from its conjugate. -/
structure SplitTameChar (e : InfinitePlace E → ℤ) where
  /-- The character of the norm-one adeles. -/
  character : AutChar E
  /-- The tame part of `character`: a character of the residue field at each finite place. -/
  tamePart (w : FinPlace E) : MulChar (ResField w) ℂ
  /-- `character` has weight `e` and tame part `tamePart`. -/
  hasWeight : character.HasWeight e tamePart
  /-- The set of ramified places. -/
  ramifiedPlaces : Finset (FinPlace E)
  /-- At least one place is ramified. -/
  nonempty : ramifiedPlaces.Nonempty
  /-- The conjugate of a place of `ramifiedPlaces` is not in `ramifiedPlaces`; in particular these
  places are split. -/
  star_notMem : ∀ w ∈ ramifiedPlaces, star w ∉ ramifiedPlaces
  /-- The residue character `tamePart w` is non-trivial exactly when `w` is in `ramifiedPlaces`. -/
  ne_one_iff (w : FinPlace E) : tamePart w ≠ 1 ↔ w ∈ ramifiedPlaces
  /-- Every component of the weight `e` is positive. -/
  weight_pos (v : InfinitePlace E) : 0 < e v

attribute [instance] SplitTameChar.hasWeight

variable {E}

/-! ### Reading the components at a set of places -/

variable {μ : InfinitePlace E → ℤ} {P A π} (𝔠 : SplitTameChar E μ) (a b : AutChar E)
  (f : 𝒮 (S.hom T)) (v : Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns s s'))))
  (Ψ : _ → ℂ) (i : P)

/-- The ring map from the integers of ∏_{w∈P} E_w to the residue field at the place i of P. -/
def residueAt {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} (i : P) :
    O (F := LocProd P) →+* ResField i.1 :=
  (residue (LocInt i.1)).comp
    ((evalRingHom (fun w : P ↦ LocField w.1) i).restrict O (LocInt i.1) (by aesop (add simp
      mem_O_locProd)))

omit [WeilData E]

/-! ### Units at the places of P -/

@[simp]
lemma isUnit_iff_residueAt_ne_zero {u : O} : IsUnit u ↔ ∀ i : P, residueAt i u ≠ 0 := by
  simp [residueAt, ResField, Subtype.ext_iff, isUnit_iff_exists_inv, Classical.skolem, funext_iff,
    mem_O_locProd, forall_and]
  rfl

/-- The residue at `i` of an integral `u` is zero exactly when the component `u i` has valuation
below `1`. -/
@[local simp]
lemma residueAt_eq_zero {u : O} : residueAt i u = 0 ↔ Valued.v (u.val i) < 1 :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp)

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.ZeroTerm
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Zero term and mixed model of the Weil representation: slices and θ as a sum of slices

This file works with a splitting (Witt decomposition) `D` of `V = (range l ⊕ range k) ⊥ ι V₀`.
A vector `f` of `𝒮 V` is applied to an adelic vector `x` through its theta function:
`f x = θ (ϱ(x) f)` (`New.Space.theta_rho`). The file defines the zero term ev = `D.zeroTerm` :
𝒮 V → 𝒮 V₀ and the slices f[x] = `D.slice x f` = ev(ϱ(l x) f), and proves that the slices obey
the mixed law. It shows that zero terms can be taken in stages and that the zero term depends only
on `ι` and the span of `k`. It studies families obeying the mixed law at adapted points, bounds
sums of slices over rational points and writes θ_V as the sum of θ_{V₀} over the slices.

## Main definitions and results

* `New.Space.Splitting.zeroTerm`: the zero term `𝒮 V → 𝒮 V₀`, the mean of `f (ι y + k b)` over
  `b ∈ 𝔸^p / E^p`; `New.Space.Splitting.slice x` is `D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)`.
* `New.Space.Splitting.tsum_enorm_slice_le`, `New.Space.Splitting.hasSum_theta_slice`:
  over the rational points `ξ`, `∑_ξ ‖f[ξ]‖ ≤ M ‖f‖` and `θ_V f = ∑_ξ θ_{V₀} (f[ξ])`.
* `New.Space.Splitting.IsAdapted.slice_omega_vacElem`: for `g` adapted to `t`, the slices of
  ω(g) vac are a nonzero constant times `‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`. The case
  of any `g` when `V₀` is zero needs the Iwasawa decomposition and is
  `New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty`, in
  `Lib.SiegelWeil.Formula.LagrangianZeroTerms`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry ι from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsMixedLaw`: The law T x (ϱ(la + ιw + kb) f) = β(2x + a, b) ϱ(w) T (x + a) f
  of a mixed Schrödinger model, for maps `T x : 𝒮 V → 𝒮 V₀` with `x` in `𝔸^p`.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ThetaInvariance` for sources.
-/

noncomputable section

namespace New.Space

/-! ## Zero terms in stages and independence of the splitting -/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space.Splitting

variable {E n n₀ p n₁ q : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] {s₀ : n₀ → ℤˣ}
  (V : Space E n s) (V₀ : Space E n₀ s₀) [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

variable [Fintype p] [DecidableEq p] {V V₀} (D : V.Splitting V₀ p) (D' : V₀.Splitting V₁ q)

omit [DecidableEq p] [Fintype q] [DecidableEq q] in
lemma map_mulVec_mem_ratVectors (c : Matrix q p E) :
    ∀ b ∈ New.ratVectors E p, c.map toAdele *ᵥ b ∈ New.ratVectors E q := by
  rintro _ ⟨a, rfl⟩
  exact ⟨c *ᵥ a, funext (toAdele.map_mulVec c a)⟩

namespace Splitting

/-- The adelic frame k of a composite splitting consists of the frame k of the first splitting and
the image under its embedding ι of the frame k of the second. -/
lemma comp_kAdelic : (D.comp D').kAdelic = D.kAdelic.fromCols (D.iAdelic * D'.kAdelic) := by
  simp [kAdelic, comp, fromCols_map, iAdelic, ratMap, Matrix.mul_assoc]

/-- If the frame k′ of a second splitting D′ of V over V₀ has no l-coordinate in D and both
splittings read off the same V₀-coordinate, then k′ is spanned by k, with its k-coordinates in D as
coefficients. -/
lemma kAdelic_mul_kCoord_mul_kAdelic (D : V.Splitting V₀ p) (D' : V.Splitting V₀ q)
    (h_lCoord : D.lCoord * D'.kAdelic = 0) (h_iCoord : D'.iCoord = D.iCoord) :
    D.kAdelic * (D.kCoord * D'.kAdelic) = D'.kAdelic := by
  -- Apply the identity k kCoord + ι iCoord + l lCoord = 1 to k′; the last two terms vanish.
  simpa [Matrix.add_mul, ← h_iCoord, h_lCoord, Matrix.mul_assoc] using
    congrArg (· * D'.kAdelic) D.sum_frame_mul_coord_eq_one

/-- The zero term depends only on the embedding ι of V₀ and the span of the frame k. Two splittings
of V over V₀, with isotropic frames k and k′ (of possibly different index sets), have the same
zero-term map 𝒮(V) → 𝒮(V₀) if their embeddings of V₀ coincide and k*Jk′ = 0; given the first
condition, the second says that k and k′ span the same subspace. -/
lemma zeroTerm_congr [WeilData E] (D : V.Splitting V₀ p) (D' : V.Splitting V₀ q)
    (hk : D.kᴴ * V.J * D'.k = 0) (hi : D'.i = D.i) : D'.zeroTerm = D.zeroTerm := by
  -- The frames `D.kAdelic` and `D'.kAdelic` differ by a rational matrix that is onto, which
  -- preserves the mean.
  have hiA : D'.iAdelic = D.iAdelic := by simp [hi, iAdelic]
  have hiT : D'.iCoord = D.iCoord := by rw [iCoord, hiA, iCoord]
  -- As `k` and `k'` are orthogonal, each has no `l`-coordinate in the other splitting, so each is
  -- spanned by the other.
  have hk_symm : D'.kᴴ * V.J * D.k = 0 := by
    simpa [conjTranspose_J, Matrix.mul_assoc] using congrArg conjTranspose hk
  have h_span : D.kAdelic * (D.kCoord * D'.kAdelic) = D'.kAdelic :=
    D.kAdelic_mul_kCoord_mul_kAdelic D' ((V.gram_at_point_eq_map D.k D'.k).trans (by simp [hk])) hiT
  have h_span_symm : D'.kAdelic * (D'.kCoord * D.kAdelic) = D.kAdelic :=
    D'.kAdelic_mul_kCoord_mul_kAdelic D
      ((V.gram_at_point_eq_map D'.k D.k).trans (by simp [hk_symm])) hiT.symm
  let φ : (p → 𝔸 E) →+ (q → 𝔸 E) := (D'.kCoord * D.kAdelic).toLin'
  have h_surj : Function.Surjective φ :=
    fun x ↦ ⟨D.kCoord *ᵥ D'.kAdelic *ᵥ x, by simp [φ, h_span]⟩
  -- The change of frame is the rational Gram matrix `D'.lᴴ * V.J * D.k`.
  have h_change : D'.kCoord * D.kAdelic = (D'.lᴴ * V.J * D.k).map toAdele :=
    V.gram_at_point_eq_map D'.l D.k
  have h_rat : ∀ a ∈ New.ratVectors E p, (D'.kCoord * D.kAdelic) *ᵥ a ∈ New.ratVectors E q := by
    simpa only [h_change] using map_mulVec_mem_ratVectors (D'.lᴴ * V.J * D.k)
  -- Pull the mean over `𝔸^q / E^q` back along the change of frame.
  ext f y
  rw [zeroTerm_apply, ← quotMean_comp (New.ratVectors E p) φ (isContPeriodic_along_k f _) h_rat
    h_surj (toLin' _).continuous_on_pi]
  simp [φ, hiA, h_span_symm, zeroTerm_apply]

end Splitting

end New.Space

namespace New.Space.Splitting

/-!
## Vacua and named finite data in the mixed model at adapted points

This section treats any family `T` of maps that obeys the law of a mixed Schrödinger model of a
splitting `V = l Eᵖ ⊕ V₀ ⊕ k Eᵖ` (`New.Space.Splitting.IsMixedLaw`), at a point `g` adapted to `t`
(`New.Space.Splitting.IsAdapted`). The slices `New.Space.Splitting.slice` are such a family.

* `New.Space.Splitting.IsAdapted.omega_projOn_adelic_of_isMixedLaw`: the values of `T` on a
  vector that is a vacuum above a set `S` of finite places and its conjugate.
* `New.Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw`: the law determines the values
  of `T` on ω(g) vac up to a constant.
* `New.Space.Splitting.IsAdapted.omega_schrodingerOp_of_isMixedLaw`: the datum named by `Ψ` becomes
  the datum named by the partial Fourier transform `New.Space.Splitting.sliceDatum` of `Ψ`.

`S.conjClosure` is the union of `S` and its conjugate, `idem S • x` the part of `x` above `S`,
`New.integralBox n S` the vectors integral on `S`, `New.finVec x` the adelic vector `(0, α x)`,
and `half` the finite adele `1/2`.
-/

/-!
## Sums over rational points, θ as a sum of slices, and the slices of the vacuum

* `New.Space.Splitting.exists_tsum_slice_le`: a bound on `∑_ξ ‖f[φ ξ]‖` along any additive map
  `φ`. The bound is `#(φ⁻¹B) · M · ‖f‖`, with a compact `B` and a constant `M` that are independent
  of `φ` and `f`; it may be infinite.
-/

section RationalSums

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsDualFamily _root_.NumberField _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.ContinuousLinearMap

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (f : 𝒮 V)

/-- There are a compact B in 𝔸^p and M such that, for every additive group homomorphism φ into 𝔸^p
and every f in 𝒮(V), ∑_ξ ‖f[φ(ξ)]‖ ≤ #(φ⁻¹B) · M · ‖f‖, where f[x] is the mixed model along the
splitting D. -/
lemma exists_tsum_slice_le :
    ∃ B : Set (p → 𝔸 E), IsCompact B ∧
      ∃ M : NNReal, ∀ {ι : Type _} [AddGroup ι] (φ : ι →+ (p → 𝔸 E)) (f : 𝒮 V),
        ∑' ξ : ι, ‖D.slice (φ ξ) f‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖f‖ₑ := by
  -- Wiener's bound needs one vector u with u(0) ≠ 0 whose translates along l have, under
  -- `D.zeroTerm`, the norms of translates of an integrable function. Take u = ω(g) vac with g
  -- adapted to 1: then `D.slice x u` = c |`vacuumFn x`|² vac, which is integrable in x.
  obtain ⟨g, hg, -⟩ := D.exists_isAdapted_and_frame_eq 1
  obtain ⟨c, hc⟩ := hg.exists_omega_vacElem_of_isMixedLaw D.isMixedLaw_slice
  have h_int : MeasureTheory.Integrable
      (fun x : p → 𝔸 E ↦ (c * (‖vacuumFn x‖ ^ 2 : ℝ)) • V₀.vacElem) vacuumMeasure :=
    ((integrable_norm_sq (stdSpace E p).vacElem).ofReal.const_mul c).smul_const V₀.vacElem
  let κ : (p → 𝔸 E) →L[𝔸 E] n → 𝔸 E := ⟨D.lAdelic.toLin', (toLin' _).continuous_on_pi⟩
  have h_norm (z : n → 𝔸 E) (x : p → 𝔸 E) :
      ‖D.zeroTerm (V.ϱ (z + D.lAdelic *ᵥ x) (V.ω g V.vacElem))‖ₑ =
        ‖(c * (‖vacuumFn (D.lCoord *ᵥ z + x)‖ ^ 2 : ℝ)) • V₀.vacElem‖ₑ := by
    rw [← slice_zero, isMixedLaw_slice, hc]
    simp [← ofReal_norm, norm_smul, mulVec_add, Heisenberg.norm_eq_one, Heisenberg.Rep.norm_map]
  -- `( :)`: `V.ϱ` is by definition the Heisenberg operator of the model.
  exact (wiener_bound D.zeroTerm (right_ne_zero_of_mul_eq_one (conj_delta_mul_weilRep_vacElem _ g))
    κ h_int D.lCoord.mulVec (by simpa [κ, vacElem] using! h_norm) :)

/-- There is M such that ∑_{ξ ∈ E^p} ‖f[ξ]‖ ≤ M‖f‖ for all f in 𝒮(V). -/
lemma tsum_enorm_slice_le :
    ∃ M : NNReal, ∀ f : 𝒮 V, ∑' ξ : p → E, ‖D.slice (toAdele ∘ ξ) f‖ₑ ≤ M * ‖f‖ₑ := by
  -- The compact set `B` contains only finitely many rational vectors.
  obtain ⟨B, hB, M, hM⟩ := D.exists_tsum_slice_le
  let φ : (p → E) →+ p → 𝔸 E := (toAdele (E := E)).toAddMonoidHom.compLeft p
  have h_fin : (φ ⁻¹' B).Finite := isCovolOneLattice_ratVectors.finite_preimage hB
  exact ⟨(φ ⁻¹' B).ncard * M, fun f ↦ by simpa [← h_fin.cast_ncard_eq] using! hM φ f⟩

lemma summable_norm_slice : Summable fun ξ : p → E ↦ ‖D.slice (toAdele ∘ ξ) f‖ := by
  obtain ⟨M, hM⟩ := D.tsum_enorm_slice_le
  exact (ENNReal.summable_toReal ((hM f).trans_lt (by finiteness)).ne :)

/-- For a splitting `D` of `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀` and f in 𝒮(V), the family θ_{V₀}(f[ξ]), ξ
in E^p, is summable with sum θ_V(f). Here f[ξ] = `D.slice ξ f` in 𝒮(V₀) is the zero term along `k`
of ϱ(lξ)f. -/
lemma hasSum_theta_slice :
    HasSum (fun x : p → E ↦ V₀.θ (D.slice (toAdele ∘ x) f)) (V.θ f) := by
  -- Fourier inversion at 0 for the periodic function b ↦ f(k b) on 𝔸^p: the numbers
  -- θ(`D.slice ξ f`) are its Fourier coefficients for the characters b ↦ β(b, ξ)².
  have h_dual : IsDualFamily (New.ratVectors E p) fun ξ b ↦
      (adelicHeisenberg E 1).β b ((stdSpace E p).vecAtPoint ξ) ^ 2 := by
    convert (stdSpace E p).isDualFamily_beta_sq
    ext
    simp [mem_ratVectors_iff]
  have h_coeff (ξ : p → E) : V₀.θ (D.slice (toAdele ∘ ξ) f) =
      quotMean (New.ratVectors E p) fun b : p → 𝔸 E ↦
        (adelicHeisenberg E 1).β b ((stdSpace E p).vecAtPoint ξ) ^ 2 *
          f (D.iAdelic *ᵥ 0 + D.kAdelic *ᵥ b) := by
    -- The theta functional of V₀ is evaluation at 0.
    change D.zeroTerm (V.ϱ (D.lAdelic *ᵥ (toAdele ∘ ξ)) f) 0 = _
    rw [zeroTerm_apply]
    congr! with b
    -- Commute ϱ(l ξ) past ϱ(k b); the commutator is the character, and θ absorbs ϱ(l ξ).
    rw [← theta_rho, theta_eq_rawTheta, rho_swap, map_smul]
    erw [V.isThetaFunctional_rawTheta.left _ (D.symm.kAdelic_mulVec_mem_ratVectors ⟨ξ, rfl⟩)]
    simp [D.beta_eq_coords, vecAtPoint]
    -- The rest is the definition of evaluation: `θ (ϱ(k b) f) = f (k b)`.
    rfl
  simpa using fourier_inversion (D.isContPeriodic_along_k f 0)
    (V₀.θ.summable (D.summable_norm_slice f).of_norm) h_coeff 0

/-- For a Witt decomposition `D` of `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀` over a CM field `E` with Weil
data, the zero term along `k` is not the zero map. This zero term is the bounded map 𝒮(V) → 𝒮(V₀)
sending `f` to `y ↦` the mean of `θ(ϱ(ιy + kb) f)` over `b` in 𝔸^p modulo E^p. -/
lemma zeroTerm_ne_zero : D.zeroTerm ≠ 0 := by
  -- If the zero term vanished, so would all slices, and `θ` is the sum of the `θ` of the slices.
  intro h_zero
  have h_theta (f : 𝒮 V) : V.θ f = 0 := by
    simpa [slice, h_zero] using (D.hasSum_theta_slice f).tsum_eq.symm
  have h_vac : V.vacElem = 0 := by
    ext y
    simpa [theta_rho] using h_theta (V.ϱ y V.vacElem)
  simpa [h_vac] using V.dataInner_vacElem_vacElem

/-- Let `D` be a Witt decomposition `V = (l E^p ⊕ k E^p) ⊥ ι V₀` over a CM field `E` with Weil data.
Suppose `g` is adapted to `t` (`New.Space.Splitting.IsAdapted`): the columns of
`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` are orthonormal at every infinite place and have integral finite entries.
Then for `f = ω(g) vacElem` there is `c ≠ 0` such that, for every `x` in 𝔸^p, the slice (mixed
model) of `f` at `x` is `c * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`, where `vacuumFn` is
the standard adelic vacuum (Gaussian at the infinite places, twisted lattice indicator at the finite
places). -/
lemma IsAdapted.slice_omega_vacElem {g : G E s} {t : GL p (𝔸 E)} (h_adapted : D.IsAdapted g t) :
    ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  obtain ⟨c, hc⟩ := h_adapted.exists_omega_vacElem_of_isMixedLaw D.isMixedLaw_slice
  refine ⟨c, fun hc₀ ↦ ?_, hc⟩
  -- If c = 0, the law of the mixed model makes the zero term vanish on all translates of ω(g) vac,
  -- and so everywhere.
  refine D.zeroTerm_ne_zero (V.ext_of_vacElem g fun y ↦ ?_)
  rw [← slice_zero, omega_rho, isMixedLaw_slice, hc, hc₀]
  simp

end RationalSums

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.CentreCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier coefficients along the centre of a unipotent radical and their partial means

This file studies the Fourier coefficients `New.Space.Splitting.centreCoeff` of a continuous
function f on the adelic unitary group of W that is left invariant under the rational points. The
coefficients are taken along the centre of the unipotent radical of the stabiliser of an isotropic
frame. The splitting `A` splits off a hyperbolic plane with isotropic vectors u, u', `B` splits off
a frame of p vectors from its complement, and `D` splits off the image k of that frame in W. The
shifts n₊(a), n₋(b) move u and u' along k. The file studies the partial mean f⁺ of the coefficient
along `D` at a p×p matrix T over the shifts n₋(b), and the function φ⁺_g(a) = f⁺(n₊(a) g).
Exchanging u and u' gives f⁻ and φ⁻_g; the functions φ⁺_g and φ⁻_g behave like a function and its
Fourier transform. The file also defines equivariant lifts of local data and representability at the
infinite places for comparing theta integrals.

## Main definitions and results

* `New.Exchange.IsEquivariantLift`: a linear map from local data at `𝔠.ramifiedPlaces` to functions
  on the unitary group of `X`, sending a given submodule of Schwartz–Bruhat functions to automorphic
  functions.
* `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`,
  `New.Space.Splitting.shiftedMean`: the shifts n₊(a), the partial mean f⁺ and the function φ⁺_g.
* `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
  `New.Space.Splitting.shiftedMean_symm_eq_smul`: for det T ≠ 0, a relation φ⁺_{g'} = c φ⁺_g passes
  to the coefficients along `D` at the points n₋(b) n₊(a) g and to φ⁻.
* `New.Space.Splitting.partialMean_radicalElement_mul`: singularity. Let f⁺ be invariant under the
  shears at a nonempty set of finite places (`New.Space.Splitting.ShearInvariant`) at all points
  that fix e·k for an adele e (`New.Space.Splitting.frameStabilizer`). Then f⁺(h g) = f⁺(g) for h in
  the adelic radical of the stabiliser of the line of u, whenever g and h g fix e·k. The proof
  compares f⁺ with `New.Space.Splitting.borderedCentreCoeff`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; `W.Γ` is the group of rational points
  x⁻¹ U(J)(E) x in the adelic unitary group `New.G`.
* `New.Space.Splitting`: a decomposition W = (lE^p ⊕ kE^p) ⊥ iW₀ with dual isotropic frames l, k.
* `New.Space.Splitting.radicalCentre`: z(M) = 1 + k(M − M*)k*ε (ε the standard form), an element of
  the centre of the unipotent radical of the stabiliser of the frame k.
* `New.Exchange.SplitTameChar`: a character of [U(1)] of a given weight, positive at every infinite
  place, with tame part non-trivial exactly on a non-empty finite set S of places disjoint from its
  conjugate.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
-/

/-!
## Laws of the Fourier coefficients along the centre of the radical

In this section `H` is the splitting and `D` the function.
-/

namespace New.Space.Splitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.GRHReadable.New.IsDualFamily

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n p n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype n₀]
  [DecidableEq n₀] {s : n → ℤˣ}

/-- D is a continuous function on the adelic unitary group of W that is left invariant under the
rational points. -/
def _root_.GRHReadable.New.Exchange.IsAutFunction (W : Space E n s) (D : G E s → ℂ) : Prop :=
  Continuous D ∧ W.Γ.FixesLeft D

variable {W : Space E n s} {D : G E s → ℂ} {s₀ : n₀ → ℤˣ} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-- If D is continuous and left invariant under the rational points, then M ↦ D (z(M) g) is
continuous and periodic under rational matrices, z(M) being the element `H.radicalCentre M` of the
centre of the radical. -/
lemma isContPeriodic_radicalCentre (hD : IsAutFunction W D) (g : G E s) :
    IsContPeriodic (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦ D (H.radicalCentre M * g) := by
  refine ⟨hD.1.comp (by fun_prop), fun γ hγ M ↦ ?_⟩
  simp [AddChar.map_add_eq_mul, mul_assoc, hD.2 (H.radicalCentre γ) (by simp [hγ])]

variable (hD : IsAutFunction W D) {T : Matrix p p E}
include hD

/-- For D continuous and left invariant under the rational points, its Fourier coefficient at T
along the centre of the radical, the mean of ψ(tr TM) D(z(M) g) over M modulo rational matrices, is
a continuous function of g. -/
@[fun_prop]
lemma continuous_centreCoeff : Continuous (H.centreCoeff T D) := by
  -- The mean is an integral over a compact quotient, so it is enough that the integrand is jointly
  -- continuous; this can be tested before passing to the quotient.
  unfold centreCoeff quotMean
  refine (continuous_parametric_integral_of_continuous
    ((isQuotientMap_mk _).continuous_lift_prod_right ?_) isCompact_univ).congr
      fun _ ↦ setIntegral_univ
  -- by periodicity the choice of coset representatives does not matter
  simp only [Function.uncurry_apply_pair,
    (isContPeriodic_mul (H.isContPeriodic_radicalCentre hD _) T).apply_out_mk]
  exact (continuous_stdAddChar.subtype_val.comp (by fun_prop)).mul (hD.1.comp (by fun_prop))

end New.Space.Splitting

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Space.Splitting

/-!
## Coordinates of opposite and composite splittings

A splitting `H : W.Splitting W₂ p` consists of dual isotropic frames `k`, `l` of p vectors and an
embedding of the orthogonal complement `W₂`. Below, `A : W.Splitting W₀ Unit` splits off one line,
`B : W₀.Splitting W₂ p` splits `W₀`, and `A.comp B` is the splitting of `W` whose frame is the line
of `A` followed by the frame of `B`.
-/

section CompositeSplitting

open _root_.GRHReadable.Matrix _root_.Matrix

variable {E n n₂ p : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₂ : n₂ → ℤˣ}
  {W : Space E n s} {W₂ : Space E n₂ s₂} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

@[simp]
lemma symm_kAdelic (H : W.Splitting W₂ p) : H.symm.kAdelic = H.lAdelic := rfl

@[simp]
lemma symm_iAdelic (H : W.Splitting W₂ p) : H.symm.iAdelic = H.iAdelic := rfl

@[simp]
lemma symm_lCoord (H : W.Splitting W₂ p) : H.symm.lCoord = H.kCoord := rfl

@[simp]
lemma symm_iCoord (H : W.Splitting W₂ p) : H.symm.iCoord = H.iCoord := rfl

@[simp]
lemma symm_symm (H : W.Splitting W₂ p) : H.symm.symm = H := rfl

/-- For the composite of the splittings A of W and B of the complement W₀, the coordinate
`lCoord` (which reads off the coefficients of the dual frame l) has the block rows of A and of B,
the latter after the projection `A.iCoord` to W₀. -/
@[simp]
lemma comp_lCoord : (A.comp B).lCoord = fromRows A.lCoord (B.lCoord * A.iCoord) := by
  simp [lCoord, iCoord, comp_kAdelic, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.mul_assoc]

end CompositeSplitting

/-!
## Shifts of an isotropic line and partial means

The splitting `A` splits off a hyperbolic plane with isotropic vectors u (its frame) and u' (the
frame of `A.symm`), and the frame k of `D` is the image in W of the frame of `B`. The shifts
n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` move u and u' along k. Each statement
about `A` has a second form for `A.symm`, with the two signs exchanged.
-/

section PartialMeans

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

/-- The shift n₊(a) : u ↦ u − k aᴴ of the isotropic vector u of A by the image k in W of the frame
of B. Here a is an adelic row. It is a central element of the radical for the splitting
`A.symm.comp B`. -/
noncomputable def lineShift (a : Matrix Unit p (𝔸 E)) : G E s :=
  (A.symm.comp B).radicalCentre (fromBlocks 0 a 0 0)

@[fun_prop]
lemma continuous_lineShift : Continuous (A.lineShift B) := by
  unfold lineShift
  fun_prop

end PartialMeans

/-!
## Singularity of the partial mean

Invariance under the shears at a nonempty set of places spreads, by strong approximation for the
additive group, first to the centre of the radical for `A` and then to the whole radical.
-/

end New.Space.Splitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.ThetaInvariance
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed model of the Weil representation: Levi intertwining and invariance of θ

This file proves that the slice map x ↦ f[x] = `D.slice x f` of a splitting `D` is continuous and
integrable on `𝔸^p`. Take `g` with `g k = k a`, `a ∈ GL_p(𝔸)`, acting as `g₀` on `V₀`. Then ev
ω(g) = χ_𝔸(det a)⁻¹ ω(g₀) ev, where ev is the zero term and χ_𝔸 = `New.chiAdelic`. The file then
proves that θ is invariant under the rational unitary group. When `V₀` is zero, the function
x ↦ f[x] plays the part of a vector of the Schrödinger model on `𝔸^p`; this identification is not
stated here, and the space L²(𝔸^p) is not used.

## Main definitions and results

* `New.Space.Splitting.zeroTerm_omega_levi`: on the Levi subgroup, ev ω(g) = χ_𝔸(det a)⁻¹ ω(g₀) ev.
  The modulus of the scalar comes from `New.Space.Splitting.integral_dataInner_slice`. Its phase
  comes from `New.Space.Splitting.exists_hyperbolic_levi_multiplier_nonneg`.
* `New.Space.theta_omega_ratEmbed`: θ is invariant under the rational unitary group, acting through
  `New.Space.ratEmbed` and `New.Space.ω`. On a split space two opposite parabolic subgroups fix θ
  and generate the group (`New.Space.theta_omega_ratEmbed_of_splitting`). The general case follows
  by doubling: `V ⊕ V⁻` is split, and `γ` acts on it as `(γ, 1)`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry ι from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.Space.Splitting.zeroTerm`, `New.Space.Splitting.slice` (in `Lib.Weil.MixedModel.ZeroTerm`):
  the zero term ev : 𝒮 V → 𝒮 V₀, the integral of `f (ι y + k b)` over `b ∈ 𝔸^p`, and the slice
  f[x] = ev(ϱ(l x) f).

## Relation to the literature

Known result: Schrödinger and mixed models of the Weil representation and the action of parabolic
subgroups. Here the groups are adelic unitary groups of spaces `New.Space` over a CM field with
`New.WeilData`, and the vectors have integrable coefficients instead of being Schwartz functions.
The representation is normalised by its vacuum coefficient, so the formulas for the parabolic
subgroup are proved rather than taken as the definition. Source: C. Mœglin, M.-F. Vignéras, J.-L.
Waldspurger, Correspondances de Howe sur un corps p-adique, LNM 1291, 1987; S. Kudla, Splitting
metaplectic covers of dual reductive pairs, Israel J. Math. 87 (1994) 361–401; A. Weil, Acta Math.
111 (1964) n° 16–19, 41.

Known result: Adelic Weil representation of a unitary group and the invariant theta functional. Here
the CM fields have enough roots of unity and carry a splitting character and a self-dual rank-one
lattice, and the Weil representation is built without a polarisation. Vectors are integrable
coefficients against a vacuum, the splitting is fixed by the vacuum coefficient, and the sign of the
finite cocycle comes from a congruence modulo 4. Source: A. Weil, Sur certains groupes d'opérateurs
unitaires, Acta Math. 111 (1964), n° 16-19 Thm 4, n° 41 Thm 6; S. Kudla, Splitting metaplectic
covers of dual reductive pairs, Israel J. Math. 87 (1994) 361-401; H. Reiter, Metaplectic Groups and
Segal Algebras, LNM 1382 (1989) (space of data, after H. Feichtinger, On a new Segal algebra,
Monatsh. Math. 92 (1981)); E. Zelenov, p-adic Heisenberg group and Maslov index, Comm. Math. Phys.
155 (1993) 489-502, Prop. 4 (cocycle of three lattices); Robinson and Rawnsley, Mem. AMS 410 (1989)
(real normalisation).
-/

noncomputable section

namespace New.Space.Splitting

/-!
## Continuity and integrability of x ↦ f[x]

Integrability follows from the bound `New.Space.Splitting.tsum_enorm_slice_le` on sums over
`E^p` and from compactness of `𝔸^p / E^p`.
-/

section MixedModelIntegrable

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Equiv

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p)

/-- For a splitting of V over V₀ with p hyperbolic planes and f in 𝒮(V), the 𝒮(V₀)-valued
function x ↦ f[x] of the mixed model is integrable on 𝔸^p. -/
@[fun_prop]
lemma integrable_slice (f : 𝒮 V) : Integrable fun x : p → 𝔸 E ↦ D.slice x f := by
  -- The integral of the norm over `𝔸^p` is the integral over the quotient `𝔸^p / E^p`, which has
  -- finite measure, of sums over `E^p`; these sums are bounded.
  obtain ⟨C, hC⟩ := D.tsum_enorm_slice_le
  -- Translation by `x` is the action of `ϱ` at `D.lAdelic *ᵥ x`, which keeps the norm of `f`.
  have h_bound (x : p → 𝔸 E) : ∑' ξ : p → E, ‖D.slice (toAdele ∘ ξ + x) f‖ₑ ≤ C * ‖f‖ₑ := by
    simpa [← ofReal_norm, Heisenberg.Rep.norm_map] using! hC (V.ϱ (D.lAdelic.mulVec x) f)
  refine ⟨by fun_prop, ?_⟩
  -- Unfold the integral into an integral over the quotient of sums over the lattice `E^p`.
  calc ∫⁻ x : p → 𝔸 E, ‖D.slice x f‖ₑ
    _ ≤ _ := (lintegral_addOrbitMeasure_lintegral (H := New.ratVectors E p) (ν := .count)
        (D.continuous_slice f).enorm.measurable).ge
    _ < ⊤ := by
      refine IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _ ⟨C * ‖f‖₊, fun x ↦ ?_⟩
      -- The points of `ratVectors` are the `toAdele ∘ ξ`.
      erw [lintegral_count, ← (ofInjective _ (toAdele (E := E)).injective.comp_left).tsum_eq]
      exact h_bound x

end MixedModelIntegrable

/-!
## Intertwining on the parabolic subgroup

The zero term ev = `New.Space.Splitting.zeroTerm` : 𝒮 V → 𝒮 V₀ is taken along the isotropic frame
`k` of a splitting.

`New.weilMultiplier` is the multiplier Δ in the definition of `ω`. `dataInner` is the scalar product
on `𝒮`.
-/

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.G _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {g : G E s}
  (g₀ : G E s₀) (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix) (a : GL p (𝔸 E))
  (hk : D.ActsOnFrame g a.val)

/-- For a in GL_p(𝔸) and x the point of the space `New.hyperbolicSpace` of p hyperbolic planes
(signs `hyperbolicSigns p`: +1 on the first p and −1 on the last p coordinates; x is (1, −1; 1,
1)/√2 at each infinite place and integral at the finite places), some g₁ in the adelic unitary group
has matrix x⁻¹ diag(a*⁻¹, a) x. Moreover Δ(g₁)υ(det a) is a nonnegative real number, where Δ is the
multiplier `weilMultiplier` and υ is the splitting character of the Weil data. -/
lemma exists_hyperbolic_levi_multiplier_nonneg :
    ∃ g₁ : G E (hyperbolicSigns p), 0 ≤ weilMultiplier g₁ * υ.val a.det ∧
      g₁.adeleMatrix = (hyperbolicSpace E p).x⁻¹.val * fromBlocks a⁻¹.valᴴ 0 0 a.val *
        (hyperbolicSpace E p).x := by
  let g₁ : G E (hyperbolicSigns p) :=
    (hyperbolicSpace E p).toRatCoords.symm
      ⟨blockGL (star a⁻¹, a), by simp [U, fromBlocks_conjTranspose,
      fromBlocks_map, star_eq_conjTranspose, fromBlocks_multiply, ← conjTranspose_mul]⟩
  have h_mat : g₁.adeleMatrix = (hyperbolicSpace E p).x⁻¹.1 * fromBlocks a⁻¹.1ᴴ 0 0 a.1 *
    (hyperbolicSpace E p).x := rfl
  refine ⟨g₁, ?_, h_mat⟩
  -- Both `weilMultiplier` and `υ` are products of factors at the infinite places and a finite
  -- factor.
  let a_fin : GL p (𝔸f E) := a.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  have h_inf (w : NumberField.InfinitePlace E) :
      0 ≤ realMultiplier (g₁.1 w) * (a.det.val.1 w / ‖a.det.val.1 w‖) := by
    -- At `w` the frame `x` is `(1, -1; 1, 1) / √2`, so the lower right block of
    -- `x⁻¹ diag(a⁻¹ᴴ, a) x` is `(a⁻¹ᴴ + a) / 2`. Its adjoint times `a` is `(1 + aᴴ a) / 2`, whose
    -- determinant is nonnegative.
    have hx : (hyperbolicSpace E p).x.1.map (evalInf w) = (√2 : ℂ)⁻¹ • fromBlocks 1 (-1) 1 1 := rfl
    have hx_inv : (hyperbolicSpace E p).x⁻¹.1.map (evalInf w) = (√2 : ℂ)⁻¹ • fromBlocks 1 1 (-1)
      1 := rfl
    have h_lower : (g₁.adeleMatrix.map (evalInf w)).toBlocks₂₂ =
        (2 : ℂ)⁻¹ • ((a⁻¹.val.map (evalInf w))ᴴ + a.val.map (evalInf w)) := by
      have h_star : Function.Semiconj (evalInf w) star star := fun _ ↦ rfl
      simp only [h_mat, Matrix.map_mul, hx, hx_inv]
      simp [-coe_units_inv, fromBlocks_map, fromBlocks_smul, fromBlocks_multiply, smul_smul,
        conjTranspose_map (evalInf w) h_star, ← smul_add, ← mul_inv, ← Complex.ofReal_mul]
    have h_one : a⁻¹.val.map (evalInf w) * a.val.map (evalInf w) = 1 := by
      simp [← Matrix.map_mul, -coe_units_inv]
    have h_det : 0 ≤ (1 + (a.val.map (evalInf w))ᴴ * a.val.map (evalInf w)).det :=
      (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
    -- `realMultiplier` is the conjugate determinant of that block.
    have h_mult : realMultiplier (g₁.1 w) = star
      (g₁.adeleMatrix.map (evalInf w)).toBlocks₂₂.det := by
      let e_neg : {i // hyperbolicSigns p i = -1} ≃ p :=
        (Equiv.subtypeEquivRight (by simp)).trans Equiv.sumIsRight
      rw [realMultiplier, ← star_def, principalMinor, ← det_reindex_self e_neg]
      rfl
    rw [h_mult, h_lower, det_smul]
    simp [h_one, h_det, -coe_units_inv, ← det_conjTranspose, ← evalInf_apply, RingHom.map_det,
      add_mul, ← det_mul, field, div_nonneg]
  have h_fin :
      finMultiplier g₁.2 = ‖glMultiplier a_fin‖ ^ 2 * starRingEnd ℂ (chiFin a_fin.det) := by
    -- The finite part of `x` is integral, so only the two diagonal blocks count.
    have hx : (hyperbolicSpace E p).x.map (.snd ..) ∈ intGL (p ⊕ p) (Ô E) :=
      mem_intGL.2 (isOrthoIntegral_hyperbolicSpace.imp And.right And.right)
    change glMultiplier (GeneralLinearGroup.map (RingHom.snd ..)
      ((hyperbolicSpace E p).x⁻¹ * blockGL (star a⁻¹, a) * (hyperbolicSpace E p).x)) = _
    rw [map_mul, map_mul, map_inv, glMultiplier_mul_of_mem _ (inv_mem hx) hx,
      glMultiplier_fromBlocks (star a_fin⁻¹) a_fin (Equiv.refl _) (fromBlocks_map ..),
      glMultiplier_star_inv_mul]
  -- The idele `det a` has the valuations of its finite part `det a_fin`.
  rw [upsilon_eq_prod_mul_of_v_eq a_fin.det (by simp [a_fin, a.map_det]), weilMultiplier,
    mul_mul_mul_comm, ← prod_mul_distrib, h_fin]
  refine mul_nonneg (prod_nonneg fun w _ ↦ h_inf w) ?_
  -- In the finite factor, the phases of `conj (chiFin a_fin.det)` and of `υ` cancel.
  simp [chiFin, chiAdelic, field, ← coe_inv_eq_conj]

/-- Let `D` be a Witt decomposition V = (l E^p ⊕ k E^p) ⊥ i V₀, and for f in 𝒮(V) let
f[x] = `D.slice x f` in 𝒮(V₀) be its slice at x ∈ 𝔸^p. For f, f′ in 𝒮(V), the scalar product ⟨f[x],
f′[x]⟩ = ∫ conj(f[x]) f′[x] is integrable in x. -/
lemma integrable_dataInner_slice (f f' : 𝒮 V) :
    Integrable fun x : p → 𝔸 E ↦ V₀.dataInner (D.slice x f) (D.slice x f') := by
  -- `slice x f` is `zeroTerm` of a translate of `f`, which has norm `‖f‖`; so the integrand has
  -- norm at most `‖dataInner ∘ zeroTerm‖ * ‖f‖ * ‖slice x f'‖`
  refine ((D.integrable_slice f').norm.const_mul (‖V₀.dataInner ∘SL D.zeroTerm‖ * ‖f‖)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
  simpa [Heisenberg.Rep.norm_map, slice] using
    (V₀.dataInner ∘SL D.zeroTerm).le_opNorm₂ (V.ϱ (D.lAdelic *ᵥ x) f) (D.slice x f')

/-- For a Witt splitting `D` of `V` over `V₀` with frames of `p` columns, let f[x] = `D.slice x f`
in 𝒮(V₀) be the slice at x ∈ 𝔸^p. There is a constant C with ∫ ⟨f[x], f′[x]⟩ dx = C⟨f, f′⟩ for all
f, f′ in 𝒮(V). The pairing on the left is `dataInner` of 𝒮(V₀) and on the right that of 𝒮(V). -/
lemma integral_dataInner_slice :
    ∃ C : ℂ, ∀ f f' : 𝒮 V,
      ∫ x : p → 𝔸 E, V₀.dataInner (D.slice x f) (D.slice x f') = C * V.dataInner f f' := by
  -- The form on the left is invariant under the Heisenberg operators, hence a multiple of
  -- the scalar product.
  have h_inv (y : n → 𝔸 E) (f f' : 𝒮 V) :
      ∫ x, V₀.dataInner (D.slice x (V.ϱ y f)) (D.slice x (V.ϱ y f')) =
        ∫ x, V₀.dataInner (D.slice x f) (D.slice x f') := by
    -- `ϱ y` translates `x` by `lCoord *ᵥ y`, up to a character of modulus 1 and a unitary operator.
    rw [← integral_add_right_eq_self (fun x ↦ V₀.dataInner (D.slice x f) (D.slice x f'))
      (D.lCoord *ᵥ y)]
    simp [← mul_assoc]
  exact ⟨_, integral_form_eq_mul_modelInner
    (fun x ↦ V₀.dataInner.bilinearComp (D.slice x) (D.slice x))
    D.integrable_dataInner_slice h_inv⟩

include hk hi in
/-- Suppose g sends the frame k to k·a for some a in GL_p(𝔸), and g acts on the V₀-part as g₀. Then
there is a scalar c with ev(ω(g)f) = c·ω(g₀)(ev f) for all f in 𝒮(V), where ev is the zero term
`New.Space.Splitting.zeroTerm`. -/
lemma exists_zeroTerm_omega_eq_smul :
    ∃ c : ℂ, ∀ f : 𝒮 V, D.zeroTerm (V.ω g f) = c • V₀.ω g₀ (D.zeroTerm f) := by
  -- With `L = ω(g₀⁻¹) zeroTerm ω(g)`, the family `x ↦ L ϱ(lAdelic x)` obeys the same law as
  -- `slice`. At `ω(k) vacElem`, `k` adapted, both families are multiples of
  -- `‖vacuumFn x‖ ^ 2 • V₀.vacElem`, so they differ by a scalar; and the translates of
  -- `ω(k) vacElem` determine a bounded map (`ext_of_vacElem`).
  obtain ⟨k, h_adapted, -⟩ := D.exists_isAdapted_and_frame_eq 1
  let L : 𝒮 V →L[ℂ] 𝒮 V₀ := V₀.ω g₀⁻¹ ∘L D.zeroTerm ∘L V.ω g
  have hL_k (b : p → 𝔸 E) (f : 𝒮 V) : L (V.ϱ (D.kAdelic *ᵥ b) f) = L f := by
    simp_all [L, ← slice_zero, omega_rho]
  have hL_i (w : n₀ → 𝔸 E) (f : 𝒮 V) : L (V.ϱ (D.iAdelic *ᵥ w) f) = V₀.ϱ w (L f) := by
    simp [L, hi, ← adeleMatrix_mul, ← D.lCoord.mul_assoc, D.lCoord_mul_adeleMatrix hk, ← slice_zero,
      omega_rho,
      Matrix.mul_assoc]
  have h_law : D.IsMixedLaw fun x : p → 𝔸 E ↦ L ∘L V.ϱ (D.lAdelic *ᵥ x) :=
    D.isMixedLaw_comp_rho L hL_k hL_i
  obtain ⟨c', hc'_ne, hc'⟩ := h_adapted.slice_omega_vacElem
  obtain ⟨c, hc⟩ := h_adapted.exists_omega_vacElem_of_isMixedLaw h_law
  have hL : L = (c / c') • D.zeroTerm := by
    have hc_ratio (x : p → 𝔸 E) : (L ∘L V.ϱ (D.lAdelic *ᵥ x)) (V.ω k V.vacElem) =
        (c / c' * (c' * ‖vacuumFn ((1 : GL p (𝔸 E)).valᴴ *ᵥ x)‖ ^ 2)) • V₀.vacElem := by
      rw [hc, ← mul_assoc, div_mul_cancel₀ c hc'_ne]
    refine V.ext_of_vacElem k fun y ↦ ?_
    calc L (V.ω k (V.ϱ y V.vacElem))
      _ = (L ∘L V.ϱ (D.lAdelic *ᵥ 0)) (V.ϱ (k.adeleMatrix *ᵥ y) (V.ω k V.vacElem)) := by
        simp [omega_rho]
      _ = ((c / c') • D.zeroTerm) (V.ω k (V.ϱ y V.vacElem)) := by
        rw [h_law]
        simp [↓hc_ratio, hc', smul_smul, ← slice_zero, omega_rho, mul_left_comm]
  exact ⟨c / c', fun f ↦ by
    simpa [L, rep_apply_apply] using congrArg (V₀.ω g₀) (DFunLike.congr_fun hL f)⟩

omit [WeilData E] in
/-- The push-forward of the volume under `x ↦ aᴴ x` is `|det a|⁻¹` times the volume: for continuous
F on 𝔸^p, the integral of F(aᴴ x) is |det a|⁻¹ times the integral of F. -/
lemma integral_comp_conjTranspose_mulVec (a : GL p (𝔸 E)) {F : (p → 𝔸 E) → ℝ} (hF : Continuous F) :
    ∫ x : p → 𝔸 E, F (a.valᴴ *ᵥ x) = (ideleAbs a.det)⁻¹ * ∫ x : p → 𝔸 E, F x := by
  simpa [↓volume_map_mulVec_adele, star_eq_conjTranspose] using
    (integral_map (μ := volume) (φ := fun x ↦ (star a).val *ᵥ x) (by fun_prop)
      hF.aestronglyMeasurable).symm

/-- Let the group element k have as columns, reordered by e, those of the matrix of D's frames
times diag(x, 1) (`frameAt 1 1` is the matrix of the frames; x is the point of hyperbolic space),
and let g₁ have the matrix x⁻¹ diag(a*⁻¹, a) x. Then the conjugate by k of the Levi element of
(a, g₀) is block diagonal with blocks g₁, g₀, so its multiplier Δ is the product of theirs. -/
lemma weilMultiplier_conj_levi {k : G E s} {e : (p ⊕ p) ⊕ n₀ ≃ n} {g₁ : G E (hyperbolicSigns p)}
    (hs : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀)
    (h_frame : D.frameAt 1 1 * fromBlocks (o := n₀) (hyperbolicSpace E p).x.val 0 0 1 =
      k.adeleMatrix.submatrix id e)
    (hg₁ : g₁.adeleMatrix = (hyperbolicSpace E p).x⁻¹.val * fromBlocks a⁻¹.valᴴ 0 0 a.val *
      (hyperbolicSpace E p).x) :
    weilMultiplier (k⁻¹ * D.levi (a, g₀) * k) = weilMultiplier g₁ * weilMultiplier g₀ := by
  have h_block :
      (D.levi (a, g₀)).adeleMatrix * (D.frameAt 1 1 * fromBlocks (o := n₀)
        (hyperbolicSpace E p).x.val 0 0 1) =
        D.frameAt 1 1 * fromBlocks ((hyperbolicSpace E p).x.val * g₁.adeleMatrix) 0 0
          g₀.adeleMatrix := by
    simp [hg₁, frameAt, ← Matrix.mul_assoc, fromCols_mul_fromBlocks, levi_mul_lAdelic,
      actsOnFrame_levi, levi_mul_iAdelic]
  have h_inv : k⁻¹.adeleMatrix.submatrix e id * k.adeleMatrix.submatrix id e = 1 := by
    simp [← submatrix_mul _ _ _ id _ Function.bijective_id, ← G.adeleMatrix_mul]
  refine weilMultiplier_fromBlocks hs ?_
  calc (k⁻¹ * D.levi (a, g₀) * k).adeleMatrix.submatrix e e
    _ = k⁻¹.adeleMatrix.submatrix e id * ((D.levi (a, g₀)).adeleMatrix * k.adeleMatrix.submatrix id
      e) := by
      simp [↓adeleMatrix_mul, submatrix_mul _ _ _ id, mul_assoc]
    _ = k⁻¹.adeleMatrix.submatrix e id * (k.adeleMatrix.submatrix id e * fromBlocks g₁.adeleMatrix 0
      0 g₀.adeleMatrix) := by
      simp [← h_frame, h_block, Matrix.mul_assoc, fromBlocks_multiply]
    _ = fromBlocks g₁.adeleMatrix 0 0 g₀.adeleMatrix := by
      rw [← Matrix.mul_assoc, h_inv, Matrix.one_mul]

/-- A scalar c with |c|² = |det a| and c J conj(m) = I, for reals I > 0, J ≥ 0 and a complex m with
m υ(det a) ≥ 0, is χ_𝔸(det a)⁻¹. -/
lemma eq_inv_chiAdelic_of_norm_sq_of_phase {c m : ℂ} {I J : ℝ} (hI : 0 < I) (hJ : 0 ≤ J)
    (h_abs : ‖c‖ ^ 2 = ideleAbs a.det) (h_phase : c * J * star m = I)
    (h_sign : 0 ≤ m * υ.val a.det) :
    c = (chiAdelic a.det)⁻¹ := by
  -- The signs make `c * υ(det a)` positive, so it is `‖c‖`.
  have h_pos : 0 < c * υ.val a.det := by
    refine pos_of_mul_pos_left (b := star (m * υ.val a.det)) ?_ (star_nonneg_iff.2 h_sign)
    have h_prod : 0 < c * star m * J := by rwa [mul_right_comm, h_phase, Complex.zero_lt_real]
    simpa [field, ← coe_inv_eq_conj] using pos_of_mul_pos_left h_prod (by positivity)
  have h_norm : ‖c‖ = c * υ.val a.det := by simpa [norm_coe] using norm_of_nonneg' h_pos.le
  simp [chiAdelic, ← h_abs, h_norm]

omit [WeilData E] in
/-- The Levi element attached to `(a, g₀)` sends the vector `l aᴴ x` to `l x`. -/
lemma levi_mulVec_lAdelic_mulVec_conjTranspose_mulVec (x : p → 𝔸 E) :
    (D.levi (a, g₀)).adeleMatrix *ᵥ D.lAdelic *ᵥ a.valᴴ *ᵥ x = D.lAdelic *ᵥ x := by
  simp [levi_mul_lAdelic, ← Matrix.mul_assoc, Matrix.mul_assoc D.lAdelic, ← conjTranspose_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For the Levi element `D.levi (a, g₀)` attached to `a ∈ GL_p(𝔸)` and `g₀` in the group of `V₀`,
one has ev ω(`D.levi (a, g₀)`) = χ_𝔸(det a)⁻¹ ω(g₀) ev. Here ev is the zero term
`New.Space.Splitting.zeroTerm`, and `χ_𝔸 = υ |·|^(-1/2)`. -/
lemma zeroTerm_omega_levi (f : 𝒮 V) :
    D.zeroTerm (V.ω (D.levi (a, g₀)) f) = (chiAdelic a.det)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  -- The scalar `c` of `exists_zeroTerm_omega_eq_smul` is found from `integral_dataInner_slice`
  -- for `u = ω(k) vacElem`, `k` adapted, and `v = ω(g) u`: the pair `(v, v)` gives
  -- `‖c‖ ^ 2 = |det a|`, the pair `(u, v)` gives its phase.
  set g : G E s := D.levi (a, g₀) with hg
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ f : 𝒮 V, D.zeroTerm (V.ω g f) = c • V₀.ω g₀ (D.zeroTerm f) :=
    D.exists_zeroTerm_omega_eq_smul g₀ (by simp [hg, levi_mul_iAdelic]) a (D.actsOnFrame_levi a g₀)
  obtain ⟨g₁, h_sign, hg₁⟩ := exists_hyperbolic_levi_multiplier_nonneg a
  obtain ⟨k, h_adapted, e, hs, h_frame⟩ := D.exists_isAdapted_and_frame_eq 1
  let u : 𝒮 V := V.ω k V.vacElem
  let v : 𝒮 V := V.ω g u
  let φ (x : p → 𝔸 E) : ℝ := ‖vacuumFn x‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ x, D.slice x u = (w * φ x) • V₀.vacElem := by
    simpa [φ] using h_adapted.slice_omega_vacElem
  -- The element `g` moves `l aᴴ x` to `l x`.
  have hv (x : p → 𝔸 E) : D.slice x v = c • V₀.ω g₀ (D.slice (aᴴ *ᵥ x) u) := by
    rw [slice, ContinuousLinearMap.comp_apply,
      ← D.levi_mulVec_lAdelic_mulVec_conjTranspose_mulVec g₀ a x, ← omega_rho]
    exact hc _
  obtain ⟨C, hC⟩ := D.integral_dataInner_slice
  -- The three pairings, with `I = ∫ φ²`, `J = ∫ φ(aᴴ x) φ(x)` and `∫ φ(aᴴ x)² = I / |det a|`.
  let I : ℝ := ∫ x, φ x * φ x
  let J : ℝ := ∫ x, φ (a.valᴴ *ᵥ x) * φ x
  have hI : 0 < I := by
    -- the integrand of the pair `(u, u)` has norm `‖w‖² φ²`, which is not zero at `0`
    simpa [hu, hw, φ, I, mul_mul_mul_comm ‖w‖, integral_const_mul] using
      integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop)
        (D.integrable_dataInner_slice u u).norm (fun _ ↦ norm_nonneg _)
        (by simp [hu, hw, φ, vacuumFn])
  have hφ_cont : Continuous φ := (cont (adelicHeisenberg E 1)).norm.pow 2
  have h_scale : ∫ x, φ (a.valᴴ *ᵥ x) * φ (a.valᴴ *ᵥ x) = (ideleAbs a.det)⁻¹ * I :=
    integral_comp_conjTranspose_mulVec a (hφ_cont.mul hφ_cont)
  -- If the integrand of `hC` is `r * F x` with `F` real, the constant `r` comes out.
  have pair (f f' : 𝒮 V) {r : ℂ} {F : (p → 𝔸 E) → ℝ}
      (h : ∀ x : p → 𝔸 E, V₀.dataInner (D.slice x f) (D.slice x f') = r * F x) :
      r * (∫ x, F x : ℝ) = C * V.dataInner f f' := by
    simp [← hC, h, integral_const_mul, integral_complex_ofReal]
  have h_uu : w * star w * I = C := by
    refine (pair u u fun x ↦ ?_).trans (by simp [u])
    simp [hu]
    ring
  -- the scalar product of `u` and `ω(g) u` is `(conj weilMultiplier(k⁻¹gk))⁻¹`
  have h_coeff : V.dataInner u v = (star (weilMultiplier g₁ * weilMultiplier g₀))⁻¹ := by
    rw [← D.weilMultiplier_conj_levi g₀ a hs h_frame hg₁]
    exact V.dataInner_omega_vacElem_omega g k
  have h_uv : w * star w * c * (star (weilMultiplier g₀))⁻¹ * J = C * V.dataInner u v := by
    refine pair u v fun x ↦ ?_
    simp [hu, hv, dataInner_vacElem_omega_vacElem]
    ring
  have h_vv : w * star w * (c * star c) * ↑((ideleAbs a.det)⁻¹ * I) = C := by
    rw [← h_scale]
    refine (pair v v fun x ↦ ?_).trans (by simp [u, v])
    simp [hu, hv]
    ring
  rw [← h_uu] at h_vv
  rw [← h_uu, h_coeff] at h_uv
  have h_phase : c * J * star (weilMultiplier g₁) = I := by
    simpa [field, hw, weilMultiplier_ne_zero g₁, weilMultiplier_ne_zero g₀] using h_uv
  have h_abs : ‖c‖ ^ 2 = ideleAbs a.det := by
    simpa [field, mul_conj, hw, normSq_eq_norm_sq, -ofReal_pow] using h_vv
  rw [hc, eq_inv_chiAdelic_of_norm_sq_of_phase a hI (integral_nonneg fun x ↦ by positivity) h_abs
    h_phase h_sign]

include hi in
/-- Let `D` split `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀`, and let `g` satisfy gk = ka for a p×p adelic
matrix a whose determinant is the idele d. Suppose also that the V₀-block of g is g₀ in the adelic
group of V₀. Then ev(ω(g)f) = υ(d)⁻¹ |d|^{1/2} ω(g₀) ev(f) for all f, where ev is the zero term
along k, υ is the splitting character of the Weil data, and the scalar is the inverse of
χ_𝔸(d) = υ(d)|d|^{−1/2}. The V₀-block is `iCoord * g * iAdelic`, with `iAdelic` the adelic embedding
ι of V₀ and `iCoord` the projection to its coordinates. When V₀ is zero, this is the value at the
origin of the formula for the Siegel parabolic subgroup in the Schrödinger model. -/
lemma zeroTerm_omega {a : Matrix p p (𝔸 E)} (hk : D.ActsOnFrame g a) (d : (𝔸 E)ˣ)
    (h_det : a.det = d.val) (f : 𝒮 V) :
    D.zeroTerm (V.ω g f) = (chiAdelic d)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  -- Write `g = radicalElement c b * levi (a, g₀)`. The Levi factor is `zeroTerm_omega_levi`; the
  -- scalar by which `radicalElement c b` acts on `zeroTerm` is trivial, because
  -- `radicalElement c b` is a commutator (`exists_levi_mul_radicalElement_eq`).
  obtain ⟨c, b, a', g₀', rfl, rfl, hg₀⟩ := D.exists_eq_radicalElement_mul_levi hk
  obtain rfl : a'.det = d := Units.ext h_det
  obtain rfl : g₀' = g₀ := ext_adeleMatrix (hg₀.trans hi)
  have h_scalar (b₁ : Matrix p p (𝔸 E)) :
      ∃ z : ℂ, ∀ u : 𝒮 V, D.zeroTerm (V.ω (D.radicalElement c b₁) u) = z • D.zeroTerm u := by
    obtain ⟨h_frame, h_block⟩ : D.ActsOnFrame (D.radicalElement c b₁) 1 ∧
        D.iCoord * ((D.radicalElement c b₁).adeleMatrix * D.iAdelic) = 1 :=
      D.exists_eq_radicalElement_iff.1 ⟨c, b₁, rfl⟩
    simpa using D.exists_zeroTerm_omega_eq_smul 1 (h_block.trans adeleMatrix_one.symm) 1 h_frame
  choose z hz using h_scalar
  obtain ⟨t, b', h_comm⟩ : ∃ (t : GL p (𝔸 E)) (b' : Matrix p p (𝔸 E)),
      D.levi (t, 1) * D.radicalElement c b' = D.radicalElement c b' * D.radicalElement c b * D.levi
        (t, 1) :=
    D.exists_levi_mul_radicalElement_eq c b
  let m : G E s := D.levi (t, 1) * D.radicalElement c b'
  -- Both sides are `zeroTerm u` times the product of `z b`, `z b'` and `(chiAdelic t.det)⁻¹`.
  have h_unip (u : 𝒮 V) : D.zeroTerm (V.ω (D.radicalElement c b * m) u) = D.zeroTerm (V.ω m u) :=
    calc D.zeroTerm (V.ω (D.radicalElement c b * m) u)
      _ = z b' • z b • (chiAdelic t.det)⁻¹ • D.zeroTerm u := by
        simp [m, hz, zeroTerm_omega_levi, smul_comm (z b')]
      _ = D.zeroTerm (V.ω m u) := by
        simp [m, h_comm, hz, zeroTerm_omega_levi]
  -- `ω m` is onto, so `radicalElement c b` can be dropped in front of the Levi factor too.
  rw [← zeroTerm_omega_levi]
  simpa only [rep_apply_apply, mul_assoc, mul_inv_cancel_left] using
    h_unip (V.ω (m⁻¹ * D.levi (a', g₀')) f)

end New.Space.Splitting

namespace New.Space

/-! ## Invariance of θ under rational points -/

section RationalInvariance

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Exchange

variable {E : Type*} [Field E] [CMType E] {n p : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} [Fintype p] [WeilData E]

variable (V) in
/-- The subgroup of the rational unitary γ whose Weil operator ω(γ) fixes the theta functional of
V. -/
noncomputable def thetaStabilizer : Subgroup (U V.J) where
  carrier := {γ : U V.J | ∀ f : 𝒮 V, V.θ (V.ω (V.ratEmbed γ) f) = V.θ f}
  one_mem' f := by simp
  mul_mem' {γ δ} hγ hδ f := by rw [map_mul, ← rep_apply_apply, hγ, hδ]
  inv_mem' {γ} hγ f := by simpa [rep_apply_apply] using (hγ (V.ω (V.ratEmbed γ⁻¹) f)).symm

/-- Let V be split by D, with isotropic frames k, l and no middle part. A rational unitary γ that
maps the span of k to itself, γk = ka with a invertible over E, fixes the theta functional θ of V:
θ(ω(γ)f) = θ(f), where ω is the Weil representation and γ acts through the rational embedding. -/
lemma theta_omega_ratEmbed_of_mul_k (γ : U V.J) [DecidableEq p]
    (D : V.Splitting (stdSpace E Empty) p) (a : GL p E) (hk : γ.val.val * D.k = D.k * a.val)
    (f : 𝒮 V) :
    V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by
  -- Expand `θ (ω γ f)` along the splitting `D' = γ D` and `θ f` along `D` as sums over `x ∈ E^p`
  -- (`hasSum_theta_slice`): the terms agree.
  let D' : V.Splitting (stdSpace E Empty) p :=
    splittingOfGram (γ.val.val * ((D.l.fromCols D.k).fromCols D.i))
      ((U.gram_invariant γ _ _).trans D.gram_eq_hyperbolicSum) D.card_eq
  have h_l' : D'.lAdelic = (V.ratEmbed γ).adeleMatrix * D.lAdelic := by
    simp [adeleMatrix_ratEmbed, lAdelic, D', splittingOfGram, Matrix.mul_assoc]
  -- `γ` keeps the span of `D.k`, so `D'` and `D` have the same zero-term map. The middle part has
  -- no coordinates, so the conditions on it are empty.
  have h_k' : D'.k = D.k * a.val := by simp [← hk, D', splittingOfGram]
  have h_ev : D'.zeroTerm = D.zeroTerm :=
    D.zeroTerm_congr D' (by simp [h_k', ← Matrix.mul_assoc]) (Subsingleton.elim _ _)
  -- The adelic matrix of `γ` is `x⁻¹ γ x`, so it acts on `D.kAdelic = x⁻¹ k` by `a`.
  have h_frame : D.ActsOnFrame (V.ratEmbed γ) (a.map (toAdele (E := E))).val := by
    simp [ActsOnFrame, adeleMatrix_ratEmbed, kAdelic, Matrix.mul_assoc, ← Matrix.map_mul, hk]
  -- `ω γ` changes the zero term by `(chiAdelic (det a))⁻¹`, which is `1` as `det a` is rational.
  have h_law (f' : 𝒮 V) : D.zeroTerm (V.ω (V.ratEmbed γ) f') = D.zeroTerm f' := by
    simpa [GeneralLinearGroup.map_det, chiAdelic, upsilon_toAdele, ideleAbs_toAdele] using
      D.zeroTerm_omega 1 (Subsingleton.elim _ _) h_frame (a.map toAdele).det rfl f'
  have h_term (x : p → 𝔸 E) : D'.slice x (V.ω (V.ratEmbed γ) f) = D.slice x f := by
    simp [slice, h_ev, h_l', ← mulVec_mulVec, ← omega_rho, h_law]
  refine (D'.hasSum_theta_slice _).unique ?_
  simpa only [h_term] using D.hasSum_theta_slice f

/-- If V has a splitting with no middle part, every point γ of the rational unitary group fixes the
theta functional θ under the Weil representation ω: θ(ω(γ)f) = θ(f). -/
lemma theta_omega_ratEmbed_of_splitting (γ : U V.J) [DecidableEq p]
    (D : V.Splitting (stdSpace E Empty) p) (f : 𝒮 V) :
    V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by
  -- The stabilizer of `θ` contains two opposite parabolic subgroups, which generate the group.
  have h_le (D' : V.Splitting (stdSpace E Empty) p) : D'.siegelParabolic ≤ V.thetaStabilizer :=
    fun δ ⟨a, ha⟩ ↦ theta_omega_ratEmbed_of_mul_k δ D' a ha
  have h_top : V.thetaStabilizer = ⊤ := by
    rw [eq_top_iff, ← D.siegelParabolic_sup_symm_eq_top]
    exact sup_le (h_le D) (h_le D.symm)
  have h_mem : γ ∈ V.thetaStabilizer := by simp [h_top]
  exact h_mem f

variable (V) in
/-- The splitting without middle part of `V ⊕ V⁻`, with `V⁻` the space of the negative form, whose
frame `k` spans the diagonal `{(v, v)}` and whose frame `l` spans the antidiagonal `{(v, -v)}`. -/
noncomputable def diagonalSplitting : (V.sum V.neg).Splitting (stdSpace E Empty) n where
  k := fromRows 1 1
  l := fromRows ((2⁻¹ : E) • V.J⁻¹) (-((2⁻¹ : E) • V.J⁻¹))
  i := 0
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, V.isHermitian_J.inv.eq]
  gram_lk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, V.isHermitian_J.inv.eq, ← two_smul E,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_J)]
  gram_ii := Subsingleton.elim _ _
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp [two_mul]

variable {m : Type*} [Fintype m] [DecidableEq m] {t : m → ℤˣ} {V' : Space E m t}

/-- For a datum y of a second space V′, the functional f ↦ θ(f ⊠ y) is a multiple of the theta
functional of V. Here θ is the theta functional of V ⊕ V′, and ⊠ = `New.Space.boxProd` is the
tensor product 𝒮(V) × 𝒮(V′) → 𝒮(V ⊕ V′) for the evident splitting of the coordinates. -/
lemma exists_theta_boxProd_eq_mul (y : 𝒮 V') :
    ∃ c : ℂ, ∀ f : 𝒮 V, (V.sum V').θ (boxProd signs_comp_refl f y) = c * V.θ f := by
  -- It is invariant under the rational `ϱ x` of `V`, which act as `ϱ (x, 0)` on `V ⊕ V'`.
  let ℓ : 𝒮 V →L[ℂ] ℂ := (V.sum V').rawTheta ∘L (boxProd signs_comp_refl).flip y
  have h_sum : (V.sum V').IsRatInvariant (V.sum V').rawTheta :=
    (V.sum V').isThetaFunctional_rawTheta.left
  have h_inv : V.IsRatInvariant ℓ := by
    rintro _ ⟨x, rfl⟩ (f : 𝒮 V)
    have h_act : boxProd signs_comp_refl (V.ϱ (V.vecAtPoint x) f) y =
        (V.sum V').ϱ ((V.sum V').vecAtPoint (x ⊕ᵥ 0)) (boxProd signs_comp_refl f y) := by
      rw [sum_vecAtPoint, rho_boxProd]
      simp [Function.comp_def, ← Pi.zero_def]
    calc ℓ (V.ϱ (V.vecAtPoint x) f)
      _ = (V.sum V').rawTheta
            ((V.sum V').ϱ ((V.sum V').vecAtPoint (x ⊕ᵥ 0)) (boxProd signs_comp_refl f y)) :=
        congrArg (V.sum V').rawTheta h_act
      _ = ℓ f := h_sum _ ⟨x ⊕ᵥ 0, rfl⟩ _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ℓ = c • V.rawTheta := V.isThetaFunctional_rawTheta.eq_smul h_inv
  exact ⟨c, fun f ↦ by simpa [ℓ, theta_eq_rawTheta] using DFunLike.congr_fun hc f⟩

variable (V V') in
/-- The theta functional of V ⊕ V′ does not vanish on all products f ⊠ y (`New.Space.boxProd`) of
data f of V and y of V′. -/
lemma exists_theta_boxProd_ne_zero :
    ∃ (f : 𝒮 V) (y : 𝒮 V'), (V.sum V').θ (boxProd signs_comp_refl f y) ≠ 0 := by
  -- Otherwise the theta function of the vacuum `vacElem ⊠ vacElem` would vanish at every point.
  by_contra! h_zero
  have h_vac : (V.sum V').vacElem = 0 := by
    ext x
    rw [← theta_rho, ← boxProd_vacElem (V₁ := V) (V₂ := V') signs_comp_refl, rho_boxProd, h_zero,
      zero_apply]
  simpa [h_vac] using (V.sum V').dataInner_vacElem_vacElem

/-- The theta functional is invariant under rational points: θ(ω(γ)f) = θ(f) for every γ in the
rational unitary group of V and every f in 𝒮(V), where ω is the Weil representation.

A case of Weil's invariance of the theta distribution under rational points, for the unitary group
of a hermitian space V with a point, with the representation ω and the functional θ on 𝒮(V). -/
lemma theta_omega_ratEmbed (γ : U V.J) (f : 𝒮 V) : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := by
  -- Doubling. The space `W = V ⊕ V⁻` is split, so `(γ, 1)` fixes its theta functional, and with it
  -- the functionals `θ (· ⊠ y)`. These are multiples of the `θ` of `V`, not all zero.
  let W : Space E (n ⊕ n) (s ⊕ᵥ -s) := V.sum V.neg
  obtain ⟨f₀, y, h_ne⟩ := exists_theta_boxProd_ne_zero V V.neg
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ f' : 𝒮 V, W.θ (boxProd signs_comp_refl f' y) = c * V.θ f' :=
    exists_theta_boxProd_eq_mul y
  have h_act : W.ω (W.ratEmbed (U.sum rfl (γ, 1))) (boxProd signs_comp_refl f y) =
      boxProd signs_comp_refl (V.ω (V.ratEmbed γ) f) y := by
    rw [sum_ratEmbed, omega_boxProd signs_comp_refl (G.adeleMatrix_sum _)]
    simp
  refine mul_left_cancel₀ (left_ne_zero_of_mul (by rwa [hc] at h_ne) : c ≠ 0) ?_
  calc c * V.θ (V.ω (V.ratEmbed γ) f)
    _ = W.θ (W.ω (W.ratEmbed (U.sum rfl (γ, 1))) (boxProd signs_comp_refl f y)) := by
      rw [h_act, hc]
    _ = W.θ (boxProd signs_comp_refl f y) :=
      theta_omega_ratEmbed_of_splitting _ V.diagonalSplitting _
    _ = c * V.θ f := hc f

/-- A rational point γ acts on a datum f, read as the function f(x) = θ(ϱ(x)f) of the adelic vector
x, by substitution: (ω(γ)f)(x) = f(γ⁻¹x). -/
lemma omega_ratEmbed_apply (γ : U V.J) (f : 𝒮 V) (x : n → 𝔸 E) :
    V.ω (V.ratEmbed γ) f x = f ((V.ratEmbed γ)⁻¹.adeleMatrix *ᵥ x) := by
  rw [← theta_rho, ← theta_rho, ← theta_omega_ratEmbed γ (V.ϱ _ f), omega_rho]
  simp [← G.adeleMatrix_mul]

end RationalInvariance

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- A frame for the complex matrix J with signs ε: an invertible matrix p (the field `matrix`) with
pᴴJp = diag(ε). -/
class DiscreteSeries.SignFrame (J : outParam (Matrix n n ℂ)) (ε : outParam (n → ℤˣ)) where
  /-- The invertible matrix p of the frame. -/
  matrix : GL n ℂ
  /-- The matrix p satisfies pᴴJp = diag(ε). -/
  gram_eq : matrix.1ᴴ * J * matrix.1 = signMatrix ε

variable {ε : n → ℤˣ} {A : ℕ} {J : Matrix n n ℂ}
  {l : HCParam (n := n) ε} [p : SignFrame J ε] [IsHermitianInvolution J]

/-- The isomorphism of topological groups U(J) → U(diag ε), g ↦ p⁻¹gp, for the frame p of
`New.DiscreteSeries.SignFrame J ε`, so that pᴴJp = diag(ε). -/
def DiscreteSeries.frameEquiv : U J ≃ₜ* USign ε :=
  ContinuousMulEquiv.mk (U.conj p.matrix p.gram_eq).symm

/-- The function g ↦ c_λ(p⁻¹gp) on U(J), for l = 2λ and the frame p of
`New.DiscreteSeries.SignFrame J ε`, so that pᴴJp = diag(ε). -/
def HCParam.dsCoeffInFrame (l : HCParam ε) (g : U J) : ℂ := l.dsCoeff (frameEquiv g)

omit [IsHermitianInvolution J] in
@[fun_prop]
theorem continuous_dsCoeffInFrame : Continuous l.dsCoeffInFrame := by
  fun_prop [HCParam.dsCoeffInFrame]

end New

/-! ## Degree of T, invariance under the Bessel subgroups, and T†T -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.WeilAction
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laws of the Weil action of a pair: translations, real points, levels, rational maps

Let `S`, `T` be hermitian spaces (`New.Space`). A pair `p = (g, h)` of adelic points of their
unitary groups acts on `Hom(S, T)` by `x ↦ h x g⁻¹` (`New.G.onHom`). It acts on the Weil
representation of `Hom(S, T)` by `New.pairWeil S T a b p`, the Weil operator times
`New.pairChar a b p = a (det h) / b (det g)`. The file proves that this action preserves the inner
product. It also describes the action of the real points `(x, y)` of the two unitary groups of signs
`s`, `s'` on the Fock space. It then writes maps, the Heisenberg cocycle and the Heisenberg
operators of `Hom(V, V')` in rational coordinates and defines theta lifts.

## Main definitions and results

* `New.pairWeil_of_mem_Gamma`: rational points (`New.Space.Γ`) act by `f ↦ f (h⁻¹ · g)`.
* `New.pairTheta_mul`, `New.continuous_pairTheta`: the theta kernel `New.pairTheta` satisfies
  `pairTheta S T a b f (p * q) = pairTheta S T a b (pairWeil S T a b q f) p`, and it is continuous.
* `New.realPairWeil γ γ'`: the representation on the Fock space `New.PairFock E s s'` of
  `Hom(S, T)`. It is the oscillator operator of `z ↦ y z x⁻¹` times `det y ^ γ * det x ^ (-γ')` at
  each place.
* `New.pairWeil_integrated`, `New.pairWeil_integrated_all`: on `New.Space.integrated _ v f`, the
  vector `f` with its real vacuum replaced by `v`, real points act on `v` by `New.realPairWeil` and
  finite points act on `f`.
* `New.exists_level_pairWeil`: a datum in the finite part `New.Space.finitePart` of `Hom(S, T)` (the
  span of finite Heisenberg translates of the vacuum) is fixed under `New.pairWeil` by a product of
  open subgroups of the two finite adelic unitary groups.
* `New.Space.IsThetaLift`: a family of maps between spaces of forms computes the theta integrals
  between standard positive spaces.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.GInf E s`: the real points, one complex unitary group `U(diag s)` for each infinite place;
  `New.homSigns s s'` is the sign vector `(i, j) ↦ s' i * s j` of `Hom(S, T)`, and `New.realSigns`
  repeats a sign vector at every infinite place.
* `New.Fock.realWeil`: The Weil representation of U(ε) on the Fock space `𝓕 ε`; its multiplier
  `New.Fock.realMultiplier u` is the conjugate of the determinant of the negative block of u.
* `New.blockDiagAlg ε`: the complex matrices that commute with `diag ε`, that is, the block
  diagonal matrices for the partition of the indices by sign; `New.principalMinor y p` is the
  determinant of the block of `y` on the indices that satisfy `p`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.Γ` is the group
  of rational points of its unitary group, inside `New.G`.
* `New.AutChar E`: the continuous characters of the norm-one adeles `U(1)(𝔸)` that are trivial on
  rational points; `a`, `b` are such characters.
* `New.Space.hom`: The space `Hom(S, T)` of `n' × n` matrices, indexed by pairs (row, column);
  `New.matrixToVec` reads a matrix as a vector on these pairs.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.Fock.OscillatorPair`,
`Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.Periods.Unfolding` for sources.
-/

noncomputable section

namespace New

/-!
## Basic laws, translation law and continuity of theta kernels

* `New.G.onHom_mulVec`, `New.G.det_onHom`, `New.G.onHom_mem_Gamma`: matrix, determinant and
  rationality of `New.G.onHom p`.
-/

section PairBasic

open _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Kronecker _root_.RingHom _root_.GRHReadable.New.Space _root_.GRHReadable.New.G

variable {E m m' l l' R : Type*} [Field E] [CMType E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (p : G E s × G E s') (g : G E s)

/-! ### Matrices as vectors on pairs of indices -/

@[simp]
lemma vecToMatrix_matrixToVec (x : Matrix m' m R) : vecToMatrix (matrixToVec x) = x := rfl

@[simp]
lemma matrixToVec_vecToMatrix (y : m' × m → R) : matrixToVec (vecToMatrix y) = y := rfl

@[simp]
lemma matrixToVec_add [Add R] (x y : Matrix m' m R) :
  matrixToVec (x + y) = matrixToVec x + matrixToVec y := rfl

@[simp]
lemma matrixToVec_zero [Zero R] : matrixToVec (0 : Matrix m' m R) = 0 := rfl

@[simp]
lemma matrixToVec_smul {M : Type*} [SMul M R] (c : M) (x : Matrix m' m R) :
    matrixToVec (c • x) = c • matrixToVec x := rfl

/-- For matrices x and y, the dot product of the conjugate of the vector of x with the vector of y
is tr(xᴴy). -/
@[simp]
lemma star_matrixToVec_dotProduct_matrixToVec [Semiring R] [StarRing R] [Fintype m] [Fintype m']
    (x y : Matrix m' m R) :
    star (matrixToVec x) ⬝ᵥ matrixToVec y = trace (xᴴ * y) := by
  -- both sides are `∑ j, ∑ i, star (x i j) * y i j`
  simp only [dotProduct, trace, diag_apply, mul_apply, conjTranspose_apply, Pi.star_apply,
    matrixToVec]
  exact Fintype.sum_prod_type_right _

lemma matrixToVec_eq_vec_transpose (M : Matrix m' m R) : matrixToVec M = vec Mᵀ := rfl

/-- On vectors indexed by pairs, `A ⊗ₖ Bᵀ` is the map `x ↦ A x B`. -/
@[local simp]
lemma kronecker_mulVec_eq_matrixToVec [CommSemiring R] [Fintype m] [Fintype m'] (A : Matrix l' m' R)
    (B : Matrix m l R) (x : m' × m → R) :
    A ⊗ₖ Bᵀ *ᵥ x = matrixToVec (A * vecToMatrix x * B) := by
  -- Mathlib's `kronecker_mulVec_vec`, for the transpose of `vecToMatrix x`
  have h_transpose : Bᵀ * (vecToMatrix x)ᵀ * Aᵀ = (A * vecToMatrix x * B)ᵀ := by
    rw [← transpose_mul, ← transpose_mul, Matrix.mul_assoc]
  calc A ⊗ₖ Bᵀ *ᵥ x = A ⊗ₖ Bᵀ *ᵥ vec (vecToMatrix x)ᵀ := by
        rw [← matrixToVec_eq_vec_transpose, matrixToVec_vecToMatrix]
    _ = vec (Bᵀ * (vecToMatrix x)ᵀ * Aᵀ) := kronecker_mulVec_vec Bᵀ (vecToMatrix x)ᵀ A
    _ = matrixToVec (A * vecToMatrix x * B) := by rw [h_transpose, matrixToVec_eq_vec_transpose]

section

/-! ### The homomorphism to the group of Hom(S, T), and determinants -/

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] (p : G E s × G E s')
  (g : G E s)

@[simp]
lemma G.adeleMatrix_onHom : (onHom p).adeleMatrix = p.2.adeleMatrix ⊗ₖ p.1⁻¹.adeleMatrixᵀ := rfl

@[fun_prop]
lemma G.continuous_onHom : Continuous (onHom : G E s × G E s' → G E (homSigns s s')) := by
  rw [continuous_iff]
  simp only [adeleMatrix_onHom]
  fun_prop [kroneckerMap]

/-- The real components of `onHom p` are `Fock.pairHom`, the finite one is `U.kroneckerHom`. Here
`p.1.1 w`, `p.2.1 w` are the components of `g` and `h` at the infinite place `w`, and `p.1.2`,
`p.2.2` their finite components. -/
lemma G.onHom_eq :
    onHom p = (fun w : NumberField.InfinitePlace E ↦ Fock.pairHom s' s (p.1.1 w, p.2.1 w),
      U.kroneckerHom (one_mul 1) (by simp) (p.1.2, p.2.2)) := rfl

@[simp]
lemma G.coe_det : g.det.val = g.adeleMatrix.det := rfl

@[simp↓]
lemma G.det_snd : (g.det : 𝔸 E).2 = (g.2 : Matrix n n (𝔸f E)).det :=
  map_det (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) g.adeleMatrix

@[fun_prop]
lemma G.continuous_det : Continuous (det : G E s → unitary (𝔸 E)) :=
  continuous_adeleMatrix.matrix_det.subtype_mk fun g : G E s ↦ (det g).property

/-- The infinite component of `det g` is, at each infinite place `w`, the determinant of the
component of `g` at `w`. -/
@[simp↓]
lemma det_fst : (g.det : 𝔸 E).1 =
    fun w : NumberField.InfinitePlace E ↦ ((g.1 w : GL n ℂ) : Matrix n n ℂ).det :=
  funext fun w ↦ (evalInf w).map_det g.adeleMatrix

/-- The component of `det g` at a finite place `w` is the determinant of the component of `g`
at `w`. -/
@[simp↓]
lemma det_atPlace (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    g.det.val.2 w = (g.2.atPlace w).val.det := by
  rw [g.det_snd]
  exact (evalAt w).map_det _

end

end

/-- If `g` and `h` are rational points of the unitary groups of `S` and `T`, then the point of the
unitary group of `Hom(S, T)` given by `x ↦ h x g⁻¹` is rational. -/
lemma G.onHom_mem_Gamma {g : G E s} {h : G E s'} (hg : g ∈ S.Γ) (hh : h ∈ T.Γ) :
    onHom (g, h) ∈ (S.hom T).Γ := by
  -- conjugated by the points of `T` and `S`, the matrices of `h` and `g⁻¹` are rational, and the
  -- entries of their Kronecker product are products of their entries
  rw [← inv_mem_iff] at hg
  -- `↓` rewrites the memberships by entries before `simp` turns `g⁻¹ ∈ S.Γ` back into `g ∈ S.Γ`
  simp_all [↓mem_Gamma_iff_range, Space.hom, mul_assoc, mul_mem, ← mul_kronecker_mul,
    ← transpose_mul]

@[simp]
lemma pairChar_apply : pairChar a b p = a.val p.2.det * (b.val p.1.det : ℂ)⁻¹ := mul_comm ..

/-- A character of `[U(1)]` is trivial on the determinants of rational points. -/
@[simp]
lemma AutChar.apply_det_ratEmbed (γ : U S.J) : a.val (S.ratEmbed γ).det = 1 := by
  -- `det (x⁻¹ γ x) = det γ` is rational
  have h_det : toAdele ((γ : GL n E) : Matrix n n E).det = ((S.ratEmbed γ).det : 𝔸 E) :=
    (map_det ..).trans (det_units_conj ..).symm
  exact a.property (S.ratEmbed γ).det ⟨_, h_det⟩

variable [WeilData E]

/-! ### The Weil action of the pair and the theta kernel -/

/-- For p = (g, h) in G(s) × G(s′), `New.pairWeil S T a b p` is the Weil representation ω of
`S.hom T` at the element x ↦ hxg⁻¹ (`New.G.onHom p`), multiplied by the scalar
`pairChar a b p` = a(det h) b(det g)⁻¹. -/
@[local simp]
lemma pairWeil_apply (f : 𝒮 (S.hom T)) :
    pairWeil S T a b p f = pairChar a b p • ω (S.hom T) (G.onHom p) f := rfl

@[fun_prop]
lemma continuous_pairWeil :
    Continuous fun q : (G E s × G E s') × 𝒮 (S.hom T) ↦ pairWeil S T a b q.1 q.2 := by
  -- `pairChar a b q` is `a (det h) * (b (det g))⁻¹`, and `b (det g)` lies on the unit circle, so
  -- it is not zero
  simp only [pairWeil_apply, pairChar_apply]
  fun_prop (disch := simp)

/-- The Weil action `pairWeil S T a b p` of a pair preserves the inner product `dataInner` on data
for `Hom(S, T)`. -/
@[simp]
lemma dataInner_pairWeil (f f' : 𝒮 (S.hom T)) :
    dataInner (S.hom T) (pairWeil S T a b p f) (pairWeil S T a b p f') =
      dataInner (S.hom T) f f' := by
  -- `ω` preserves `dataInner`, and the factor `pairChar a b p` lies on the unit circle
  simp [field, RCLike.mul_conj, Circle.norm_coe]

/-- Let `S` and `T` be spaces over the CM field `E` (with Weil data) and `a`, `b` characters of its
norm-one adeles. Rational points `g` of `U(S)` and `h` of `U(T)` act by substitution: the value of
`pairWeil S T a b (g, h) f` at `x` is `f (h⁻¹ x g)`. Here `x` is a matrix read as a vector on pairs
of indices, on which `x ↦ h⁻¹ x g` is multiplication by the Kronecker product `h⁻¹ ⊗ₖ gᵀ`. -/
lemma pairWeil_of_mem_Gamma {g : G E s} {h : G E s'} (hg : g ∈ S.Γ) (hh : h ∈ T.Γ)
    (f : 𝒮 (S.hom T)) (x : n' × n → 𝔸 E) :
    pairWeil S T a b (g, h) f x = f (h⁻¹.adeleMatrix ⊗ₖ g.adeleMatrixᵀ *ᵥ x) := by
  -- The point `onHom (g, h)` is rational, so it acts by substitution.
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := hh
  obtain ⟨γ, hγ⟩ : G.onHom (S.ratEmbed u, T.ratEmbed v) ∈ (S.hom T).Γ :=
    onHom_mem_Gamma S T ⟨u, rfl⟩ ⟨v, rfl⟩
  rw [pairWeil_apply, Space.smul_apply, ← hγ, omega_ratEmbed_apply, hγ, ← map_inv]
  -- the character `pairChar` is trivial at rational points
  simp

/-- For a CM field `E` with Weil data, pointed hermitian spaces `S` and `T` over `E`, and
automorphic characters `a`, `b` of U(1)(𝔸), consider the theta kernel
(f, (g, h)) ↦ θ(ω_{a,b}(g,h)f). Here f is a Schwartz function in 𝒮(Hom(S,T)), g lies in `G E s`,
h lies in `G E s'`, ω_{a,b} is the Weil representation attached to `a` and `b`, and θ is the theta
functional of Hom(S,T). This kernel is jointly continuous in the datum f and the point (g, h). -/
@[fun_prop]
lemma continuous_pairTheta : Continuous ↿(pairTheta S T a b) := by fun_prop [pairTheta]

end PairBasic

/-!
## The real Weil action of a pair and the kernel property

Real points `(x, y)` of a pair of unitary groups of signs `s`, `s'` act on the Fock space of
`Hom(S, T)`.

* `New.realPairWeil_polyVector`: block diagonal points (`New.blockDiagAlg`) act on the vector
  `New.Fock.polyVector _ P` of a polynomial `P` by a substitution and a character.
* `New.realPairWeil_vacVector`: they act on the vacuum by that character.
-/

section PairReal

section

variable {E : Type} [Field E] [NumberField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (γ γ' : NumberField.InfinitePlace E → ℤ)

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.AutChar

/-- The Fock space for the signs s′_i s_j of Hom(S,T), repeated at every infinite place. -/
abbrev PairFock (E : Type) [Field E] [NumberField E] {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] (s : n → ℤˣ) (s' : n' → ℤˣ) : Type :=
  fockSpace (realSigns E (homSigns s s'))

/-- The homomorphism sending real points (x, y) to the action z ↦ y_w z x_w⁻¹ on matrices at each
infinite place w, as one block diagonal unitary matrix (`blockU`), in `USign` for the signs of
`Hom(S, T)` repeated at every infinite place. -/
def pairHomInf :
    GInf E s × GInf E s' →*
      USign fun (p : NumberField.InfinitePlace E × n' × n) ↦ homSigns s s' p.2 :=
  blockU.comp
    (MonoidHom.pi fun w ↦
      (pairHom s' s).comp ((Pi.evalMonoidHom _ w).prodMap (Pi.evalMonoidHom _ w)) :
      GInf E s × GInf E s' →* GInf E (homSigns s s'))

/-- The real Weil representation of the pair with weights γ, γ′: (x, y) acts by
∏_w (det y_w)^{γ_w} (det x_w)^{−γ′_w} times the Fock operator of z ↦ y z x⁻¹. -/
@[simps! -isSimp apply_apply]
def realPairWeil : GInf E s × GInf E s' →* PairFock E s s' →L[ℂ] PairFock E s s' where
  toFun p :=
    (∏ w : NumberField.InfinitePlace E, (p.2 w).1.1.det ^ γ w * (p.1 w).1.1.det ^ (-γ' w)) •
      realWeil (pairHomInf p)
  map_one' := by simp
  map_mul' p q := by
    simp [mul_zpow, prod_mul_distrib]
    module

/-- The real Weil action `New.realPairWeil γ γ'` is jointly continuous in the real point and the
Fock vector. -/
@[fun_prop]
lemma continuous_realPairWeil :
    Continuous fun q : (GInf E s × GInf E s') × PairFock E s s' ↦ realPairWeil γ γ' q.1 q.2 := by
  have h_pairHomInf : Continuous (pairHomInf : GInf E s × GInf E s' →
      USign fun (p : NumberField.InfinitePlace E × n' × n) ↦ homSigns s s' p.2) := by
    simp [continuous_U_iff_matrix, pairHomInf]
    fun_prop [kroneckerMap]
  simp [realPairWeil]
  fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero, zpow_ne_zero])

end

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {γ γ' : NumberField.InfinitePlace E → ℤ} [WeilData E]
  (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- The theta kernel of the pair: the action `New.pairWeil S T a b` with the theta functional. It is
continuous and left invariant under the rational points of both groups. -/
@[simps]
abbrev pairThetaKer : ThetaKernel (𝒮 (S.hom T)) S T where
  ω := pairWeil S T a b
  θ := θ (S.hom T)
  continuous := by fun_prop
  rat_mul := by simp_all [← Prod.mk_mul_mk, pairWeil_of_mem_Gamma]

/-- Finite points `(k, k')` act on `v ⊗ f` (`New.Space.integrated`, `v` a vector of the Fock space
`New.PairFock E s s'`) through `f`. -/
@[simp]
lemma pairWeil_integrated_fin (k : Gf E n) (k' : Gf E n')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((1, k), 1, k') (integrated (S.hom T) v f) =
      integrated (S.hom T) v (pairWeil S T a b ((1, k), 1, k') f) := by
  simp [← Pi.one_def, pairWeil, G.onHom_eq, Prod.mk_one_one, omega_integrated]

end PairReal

/-! ## Open levels fixing finite data -/

end New

/-!
## Maps in rational coordinates, Heisenberg cocycle and theta lifts

A space (`New.Space`) has a Gram matrix `J` over `E` and an adelic point `x`. The Weil
representation of `Hom(V, V')` is written in the adelic coordinates that the points give.

* `New.Space.homAtPoint`: passes from a matrix `w` in rational coordinates to `x'⁻¹ w x`.
* `New.Space.homBicharacter_eq`: the Heisenberg bicharacter in rational coordinates is the
  standard character of a trace.
* `New.Space.homHeisenbergOp`: the Heisenberg operator of a matrix in rational coordinates.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed models and zero terms of a pair with one split space: Levi and radical laws

Let V = range l ⊕ ιV₀ ⊕ range k be a splitting of a hermitian space V over V₀
(`New.Space.Splitting`: isotropic dual frames k, l and an isometry ι, the field `i`, from V₀), and
let T be another space. The splitting induces splittings of Hom(V,T) and Hom(T,V). This file
computes, for these, the zero term and the mixed model of the representation `New.pairWeil` of the
pair.

* `New.Space.Splitting.homSource`, `New.Space.Splitting.homTarget`: the induced splittings of
  Hom(V,T) over Hom(V₀,T) and of Hom(T,V) over Hom(T,V₀).
* `New.Space.Splitting.homSlice`: the term f[x] of an adelic n' × p matrix x in the mixed model;
  `New.Space.Splitting.hasSum_theta_homSlice`: θ(f) is the sum of the θ(f[T.x⁻¹x]) over rational
  x; `New.Space.Splitting.symm_homSource_zeroTerm_eq_integral`: the integral of the terms over
  adelic x is the zero term for the splitting with k and l exchanged;
  `New.Space.Splitting.homSlice_rho`: the law of f[x] under the Heisenberg operators.
* `New.Space.Splitting.homSource_zeroTerm_pairWeil`,
  `New.Space.Splitting.homTarget_zeroTerm_pairWeil`: the zero term of ω(g,h)f, resp. ω(h,g)f, when
  gk = km.
* `New.Space.Splitting.homSlice_levi`, `New.Space.Splitting.homSlice_radicalElement`: the laws of
  f[x] under the Levi subgroup and under the radical of the stabiliser of range k.

Notions from other files:
* `New.pairWeil V T a b (g, h)`, written ω_{a,b}(g,h): the Weil representation of x ↦ h x g⁻¹ on the
  data of Hom(V,T), twisted by a(det h) b(det g)⁻¹.
* `New.Space.ϱ`: the Heisenberg operators on the data space 𝒮 of a space.
* `New.Space.Splitting.zeroTerm` (ev): the mean of f(ιy + kb) over b in 𝔸^p / E^p;
  `New.Space.Splitting.slice x f` is ev(ϱ(lx) f).

`kAdelic`, `iAdelic` and `lAdelic` are the frames in adelic coordinates; `kCoord`, `iCoord` and
`lCoord` send kb + ιw + la to b, w and a. In formulas ȷ is `WeilData.j`, ψ is `stdAddChar`, υ is the
splitting character and * is the conjugate transpose.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.New.AutChar

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {n₀ p : Type} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s')
  (a b : AutChar E) {n₁ q : Type} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

namespace Splitting

/-! ### The induced splittings and their frames -/

/-! ### The mixed model on Hom(V,T) -/

/-- The character `New.WeilData.upsilonU1` is υ on the norm-one ideles. -/
lemma upsilonU1_apply (u : unitary (𝔸 E)) : upsilonU1.val u = υ.1 (Unitary.toUnits u) :=
  rfl

/-- On a norm-one idele u, the character `New.chiAdelic` x ↦ υ(x)|x|^(−1/2) is υ: the idele norm
of u is one. -/
@[simp↓]
lemma chiAdelic_toUnits (u : unitary (𝔸 E)) : chiAdelic (Unitary.toUnits u) = upsilonU1.val u := by
  simp [ideleAbs_eq_one_of_mem_unitary, chiAdelic, upsilonU1_apply]

/-! ### The Levi and radical laws -/

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.AdaptedSplitting
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages

A splitting `D : V'.Splitting V p` (`New.Space.Splitting`) writes a hermitian space `V'` as `V` plus
`p` hyperbolic planes, by dual isotropic frames `D.l`, `D.k` and an isometry `D.i`. An adelic matrix
is `New.Exchange.IsOrthoIntegral` if it has orthonormal columns at the infinite places and integral
finite part. The splitting `D` is adapted, `New.Exchange.IsBaseAdapted D`, if its adelic frame
`(l, k, i)` has this property.

## Main definitions and results

* `New.hyperbolicSplitting`: the hyperbolic space `New.hyperbolicSpace E p` splits
  (`New.Space.Splitting`) over the zero space `New.stdSpace E Empty`. Here `l` is the first `p`
  basis vectors and `k` is the last `p` basis vectors.
* `New.Exchange.removePlanes`: the tautological splitting over V of the sum
  `New.Exchange.hyperbolicSum` of hyperbolic planes and V. An instance shows that the tautological
  splitting is adapted.
* `New.Exchange.adaptedHomBasis`: the change of basis `(x⁻¹)ᴴ ⊗ 1` given by the adelic frame `x` of
  `T`.
* `New.Exchange.homSlice_eq_adapted_slice`: the term `A.homSlice T x` is a mixed term of
  `A.homSource T`, after the change of basis `adaptedHomBasis p T`.
* `New.Exchange.isAdapted_homSource`: if `A` is adapted, `A.homSource T` is adapted in the basis
  `adaptedHomBasis p T`.
* `New.Exchange.exists_isBaseAdapted_reindex`,
  `New.Exchange.exists_isBaseAdapted_comp_removePlanes`: an adapted splitting with a single plane
  (`e : Unit ≃ p`) can be reindexed by `Unit`. An adapted splitting can be factored through `V` plus
  some of the planes.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames (`frameAt`) is `IsOrthoIntegral`.
* `New.Space.Splitting.homSource`: From a splitting (k, l, ι) of V over V₀, the splitting of
  Hom(V,T) over Hom(V₀,T) with frames J_T⁻¹⊗(kᴴJ)ᵀ, 1⊗(lᴴJ)ᵀ, 1⊗(J₀⁻¹ιᴴJ)ᵀ.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
* `New.Space.Splitting.kCoord`, `lCoord`: the adelic matrices lᴴε, kᴴε (ε = `stdForm`), which send
  la + ιw + kb to b and to a; `iCoord`, built from ιᴴε and the signs, sends it to w.
* `New.Space.Splitting.homSlice`: `A.homSlice T x` is the zero term of `A.homSource T` after the
  Heisenberg operator of the map `x * A.kCoord` in `Hom(W', T)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

open _root_.GRHReadable.Matrix _root_.Matrix in
open _root_.Matrix in
/-- Restricting the Gram matrix `Mᴴ * J * M` to the rows and columns chosen by `e` gives the Gram
matrix of the columns of `M` chosen by `e`. -/
lemma Matrix.submatrix_conjTranspose_mul_mul {α m k l : Type*} [Fintype m]
    [NonUnitalNonAssocSemiring α] [Star α] (M : Matrix m k α) (J : Matrix m m α) (e : l → k) :
    (Mᴴ * J * M).submatrix e e = (M.submatrix id e)ᴴ * J * M.submatrix id e := rfl

/-! ## The hyperbolic space as a splitting over the zero space -/

namespace New.Exchange

/-! ## Adapted splittings and the removal of all hyperbolic planes -/

section AdaptedSplitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting

/-- The splitting `D` of `V'` over `V` (with `card p` hyperbolic planes) is adapted: the adelic
matrix with column blocks `lAdelic`, `kAdelic`, `iAdelic` has orthonormal columns at every infinite
place and integral entries at every finite place. -/
class IsBaseAdapted {E : Type} [Field E] [CMType E] {n m p : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
    {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p) : Prop where
  /-- The block matrix of the three adelic frames is orthonormal at the infinite places and integral
  at the finite places. -/
  isOrthoIntegral : IsOrthoIntegral ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} (p : Type) [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)

/-- The tautological splitting over V of the sum of `card p` hyperbolic planes and V: the
frames l, k, i are the column blocks of the identity matrix. -/
noncomputable def removePlanes : (hyperbolicSum p V).Splitting V p := by
  use (fromRows 0 1).fromRows 0, (fromRows 1 0).fromRows 0, fromRows 0 1
  all_goals simp +arith [hyperbolicSum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

end AdaptedSplitting

/-!
## Adapted splittings of Hom spaces

Here `A` is a splitting of `W'` over `W`, `T` is a space, and `A.homSource T` is the induced
splitting of `Hom(W', T)`.
-/

section AdaptedHom

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Equiv

variable {E : Type _} [Field E] [CMType E] {n n' r : Type _} {p : Type _}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} (A : W'.Splitting W p) (T : Space E r t)

/-- The invertible adelic matrix (x⁻¹)ᴴ ⊗ 1, where x is the adelic frame of T and 1 is the p×p
identity. -/
noncomputable def adaptedHomBasis {E : Type*} [Field E] [CMType E] {r : Type*}
    (p : Type*) [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] {t : r → ℤˣ}
    (T : Space E r t) : GL (r × p) (𝔸 E) := kroneckerGL (n := p) (star T.x⁻¹) 1

variable {M : Matrix n' n (𝔸 E)}

omit [Fintype n] [DecidableEq n'] [DecidableEq r] [Fintype p] in
/-- If `M` and `B` are `IsOrthoIntegral`, so is the Kronecker product of `M` and the entrywise
conjugate `Bᴴᵀ` of `B`. -/
lemma IsOrthoIntegral.kronecker {B : Matrix r p (𝔸 E)} (hM : IsOrthoIntegral M)
    (hB : IsOrthoIntegral B) : IsOrthoIntegral (M ⊗ₖ Bᴴᵀ) := by
  have hM_inf (w : NumberField.InfinitePlace E) : (M.map (evalInf w))ᴴ * M.map (evalInf w) = 1 :=
    hM.left w
  have hB_inf (w : NumberField.InfinitePlace E) : (B.map (evalInf w))ᴴ * B.map (evalInf w) = 1 :=
    hB.left w
  -- Evaluation at an infinite place commutes with `ᴴ`.
  have h_conj (w : NumberField.InfinitePlace E) : Bᴴ.map (evalInf w) = (B.map (evalInf w))ᴴ :=
    B.conjTranspose_map (evalInf w) fun _ ↦ rfl
  refine ⟨fun w ↦ ?_, fun i k ↦ ?_⟩
  · -- Evaluation at `w` commutes with `⊗ₖ`, so the product is `MᴴM ⊗ₖ (BᴴB)ᵀ = 1 ⊗ₖ 1`.
    simp [map_kronecker, h_conj, transpose_map, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul,
      hM_inf w, hB_inf w]
  · -- Each entry is an entry of `M` times the conjugate of an entry of `B`.
    simp [mul_mem, star_mem_Ô, hM.right, hB.right]

end AdaptedHom

/-!
## Composition, reindexing and staging of adapted splittings

Bookkeeping for removing hyperbolic planes from a hermitian space in several steps.
-/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.UnimodularCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Singular forms governed by unimodular coefficients

The file first computes how conjugation scales Haar measure on the hermitian `1 × 1` matrices, which
parametrise the centre of the unipotent radical of the stabiliser of an isotropic line. Its main
result, after Freitag, concerns an automorphic function `f` that is right invariant under the
integral points supported on `S ∪ S̄` and whose partial means along extra isotropic lines are
invariant under shears; `S` is a set of finite places away from the level of `f`. Suppose the
Fourier coefficient of `f` at an invertible `T` vanishes at the points that act on the frame by a
matrix `γ` on `S ∪ S̄` and by `1` elsewhere, where the normalised index `δ⁻¹ γᴴ T γ` is unimodular
on `S ∪ S̄` and `δ = ȷκκ̄`. Then this coefficient vanishes at all points that fix the frame off
`S ∪ S̄`. Lattices on `S ∪ S̄` are given by matrices `γ` whose columns span them.

## Main definitions and results

* `New.Exchange.closurePart`: the endomorphism that keeps the components on `S ∪ S̄` and replaces
  all others by 1.
* `New.Exchange.StraightPoint`, `New.Exchange.exists_straightPoint`: points whose lattice splits
  along the two isotropic lines, and the straightening of a point by singularity.
* `New.Exchange.centreCoeff_eq_zero_of_unimodular`: the vanishing theorem.

Notions from other files:
* `New.Space.Splitting`: a decomposition of a hermitian space into two dual isotropic frames k, l
  and an orthogonal complement with inclusion ι and form ε₀; `A.symm` exchanges k and l, and
  `A.comp B` has the frame (k_A, ι_A k_B).
* `New.Space.Splitting.radicalElement`: For adelic c (n₀×p, where n₀ indexes the complement) and b
  (p×p), the element of G with k ↦ k, ι ↦ ι + kc*ε₀, l ↦ l − ιc − k(½ȷ⁻¹(b + b*) + ½c*ε₀c).
* `New.Space.Splitting.lineShift`: n₊(a) = `A.lineShift B a` shifts the isotropic vector u of A to
  u − ι k_B aᴴ; n₋(b) = `A.symm.lineShift B b` shifts that of `A.symm`.
* `IsBaseAdapted`: the frames of a splitting are orthonormal at the infinite places and integral at
  the finite ones. `stdLevel E n` consists of the points that are integral at the finite places.
* `New.Space.Splitting.partialMean`, `New.Space.Splitting.shiftedMean`: f⁺(g) is the mean over b of
  the coefficient of f along D at T at n₋(b) g, and φ⁺_g(a) = f⁺(n₊(a) g); f⁻ and φ⁻ are those for
  `A.symm`.
* `New.Space.Splitting.frameStabilizer`: the points that fix a given multiple of the frame of D.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Singular forms are governed by their coefficients at unimodular indices. Here the
setting is adelic, unitary and not holomorphic, and singularity comes from invariance under shears
at a nonempty set of places. The result here is the vanishing criterion
`centreCoeff_eq_zero_of_unimodular`, proved by choosing a point at which the denominator of the
inverse determinant of the index is least. Source: E. Freitag, Singular Modular Forms and Theta
Relations, Lecture Notes in Math. 1487, Springer 1991; see also J.-S. Li, Automorphic forms with
degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

The tower property for the constant term of a theta lift along an isotropic line is in
`Lib.SiegelWeil.Tower.LargeSideConstantTerm`.
-/

noncomputable section

namespace New.Exchange

/-! ## Haar measure on the centre of the radical of an isotropic line -/

/-!
## Singular forms and unimodular coefficients

The proof takes a point with the least value of a subgroup index that measures how far the
determinant of the normalised index is from a unit.
-/

section SingularForms

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Circle _root_.Circle _root_.RingHom _root_.NumberField _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.G _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.GRHReadable.New.stdLattice

variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
variable {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p}
variable {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  {W₂ : Space E n₂ s₂} {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {U : Set (FinPlace E)}

/-- The endomorphism of the adelic unitary group that keeps the components on S ∪ S̄ and
replaces all others by 1. -/
def closurePart {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    G E s →* G E s :=
  MonoidHom.prodMap 1 (componentOn n S)

@[simp high]
lemma idemAdele_conjClosure_mul_self :
    idemAdele S.conjClosure * idemAdele S.conjClosure = idemAdele S.conjClosure := by
  simp [idem_mul_self]

@[simp]
lemma star_idemAdele_conjClosure : star (idemAdele S.conjClosure) = idemAdele S.conjClosure := by
  aesop

/-- The matrix of `closurePart S g` is that of `g` on S ∪ S̄ and the identity elsewhere. -/
@[simp]
lemma adeleMatrix_closurePart (g : G E s) :
    (closurePart (s := s) S g).adeleMatrix =
      idemAdele S.conjClosure • g.adeleMatrix + (1 - idemAdele S.conjClosure) • 1 := by
  -- compare entries at the infinite and at the finite places
  ext i k <;> by_cases h : i = k <;>
    simp [closurePart, componentOn, U.cutAt, cutGL, h]

/-! ### Fourier coefficients -/

/-! ### The index of a lattice in its dual -/

/-! ### Points that agree on `S ∪ S̄` -/

/-! ### Integrality -/

/-! ### Iwasawa blocks -/

/-! ### Straight points -/

end SingularForms

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineTerms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- The index set of the isotropic frames that split `W'.hom V'` over `W.hom V`. The right summand
indexes one line of the hyperbolic plane `Hom(A, B) ⊕ Hom(A*, B*)`, where `A`, `A*` are the lines
spanned by `A.k`, `A.l` and `B`, `B*` those spanned by `X.k`, `X.l`. -/
abbrev LineIndex (n r : Type) : Type := (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit

/-- A shortcut: the search for this instance inside larger index sets exceeds the default size. -/
instance instDecidableEqLineIndex : DecidableEq (LineIndex n r) := inferInstance

/-- The splitting of `Hom(W', V')` along `Hom(W ⊕ A*, B) ⊕ Hom(A*, V)`, over the plane
`Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`. Here `hyperbolicSum p T` is the orthogonal sum of
`card p` hyperbolic planes and `T`, and `A`, `A*`, `B`, `B*` are the lines as in `LineIndex`. -/
noncomputable def planeSplitting :
    (W'.hom V').Splitting (hyperbolicSum (Unit × Unit) (W.hom V))
      (Unit × (n ⊕ Unit) ⊕ r × Unit) := by
  -- `A.kᴴ * W'.J`, `A.lᴴ * W'.J` and `W.J⁻¹ * A.iᴴ * W'.J` are the coordinates on `W'` along
  -- `A*`, `A` and `W`. The relations of the frame follow from those of `A` and `X`.
  use fromCols (X.k ⊗ₖ (fromRows (W.J * (W.J⁻¹ * A.iᴴ * W'.J)) (A.kᴴ * W'.J))ᵀ)
      ((X.i * V.J⁻¹) ⊗ₖ (A.kᴴ * W'.J)ᵀ),
    fromCols (X.l ⊗ₖ (fromRows (W.J⁻¹ * A.iᴴ * W'.J) (A.lᴴ * W'.J))ᵀ) (X.i ⊗ₖ (A.lᴴ * W'.J)ᵀ),
    fromCols (fromCols (X.k ⊗ₖ (A.lᴴ * W'.J)ᵀ) (X.l ⊗ₖ (A.kᴴ * W'.J)ᵀ))
      (X.i ⊗ₖ (W.J⁻¹ * A.iᴴ * W'.J)ᵀ)
  all_goals
    simp [hom, hyperbolicSum, conjTranspose_J, ← W'.J⁻¹.mul_assoc, ← Matrix.mul_assoc _ (i _),
      conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki, gram_ll, gram_li, gram_il,
      gram_ii, gram_lk, gram_kl, gram_ik, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  -- `↓`: the Gram relations must fire before their subterms are simplified.
  all_goals simp [← ext_iff, A.card_eq, X.card_eq, Matrix.mul_assoc, ↓gram_ik, ↓gram_ii, ↓gram_il,
    fromBlocks_one]
  ring

variable (W V) in
/-- The two splittings over `Hom(W, V)` of the plane `Hom(A, B) ⊕ Hom(A*, B*)` plus `Hom(W, V)`.
For `β = true` the first line is the frame `l` of the translation and the second the frame `k` of
the zero term; for `β = false` the two lines are exchanged. -/
noncomputable def planeModel (β : Bool) :
    (hyperbolicSum (Unit × Unit) (W.hom V)).Splitting (W.hom V) (Unit × Unit) :=
  cond β (removePlanes (Unit × Unit) (W.hom V)) (removePlanes (Unit × Unit) (W.hom V)).symm

/-- The splitting of `Hom(W', V')` over `Hom(W, V)` behind the model `β`. -/
noncomputable def lineTermSplitting (β : Bool) : (W'.hom V').Splitting (W.hom V) (LineIndex n r) :=
  (planeSplitting A X).comp (planeModel W V β)

variable (W V) in
/-- The block-diagonal change of basis, built from `star W.x` and `adaptedHomBasis Unit V`, in which
the frame of `lineTermSplitting` is adapted (`isAdapted_lineTermSplitting`). -/
noncomputable def lineTermBasis : GL (LineIndex n r) (𝔸 E) :=
  blockGL (blockGL (kroneckerGL 1 (transposeGL (blockGL (star W.x, 1))), adaptedHomBasis Unit V), 1)

/-- The frame of `lineTermSplitting` in the basis `lineTermBasis` at the group element `1`
(`frameAt`: the columns of `l`, `k` and `i` in adelic coordinates), as a block matrix of Kronecker
products of the frames of `X` and `A`; `stdForm` is the diagonal matrix of the signs. The two models
differ by the exchange of two columns. -/
lemma frameAt_lineTermSplitting (β : Bool) :
    (lineTermSplitting A X β).frameAt 1 (lineTermBasis W V) =
      ((((X.lAdelic ⊗ₖ fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols
            (cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols
          (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E s')ᵀ A.lCoordᵀ).fromCols
              ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols
            (cond β (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols
        (X.iAdelic ⊗ₖ A.iCoordᵀ) := by
  -- Compare the three column blocks: the basis and its dual are block diagonal, so they act on each
  -- frame separately.
  simp only [Splitting.frameAt, inv_one, G.adeleMatrix_one, Matrix.one_mul, fromCols_ext_iff]
  cases β
  -- The second `simp` may open `hom` only after `hom_point_inv_mul_kronecker` has been used.
  all_goals
    simp [lineTermSplitting, lineTermBasis, adaptedHomBasis, kroneckerGL, transposeGL, ← map_inv,
      fromBlocks_conjTranspose, conjTranspose_kronecker, planeSplitting, planeModel, map_J_inv,
      conjTranspose_transpose_eq_transpose_conjTranspose, star, Space.ratMap, removePlanes, kAdelic,
      lAdelic, iAdelic, kCoord, lCoord, iCoord, Space.map_J, Splitting.symm, Splitting.comp,
      hom_point_inv_mul_kronecker, Matrix.mul_assoc, fromCols_mul_fromRows, fromCols_map,
      fromRows_map, fromCols_mul_fromBlocks, conjTranspose_map_toAdele, ← mul_kronecker_mul,
      ← transpose_mul, -coe_units_inv]
    simp [hom, transpose_fromRows, conjTranspose_nonsing_inv, fromBlocks_mul_fromRows,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← transpose_mul]

/-- If the frames of `A` and `X` are orthonormal at the infinite places and integral at the finite
ones, so is the frame of `lineTermSplitting` in the basis `lineTermBasis`. -/
lemma isAdapted_lineTermSplitting [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] (β : Bool) :
    (lineTermSplitting A X β).IsAdapted 1 (lineTermBasis W V) := by
  -- Up to signs `stdForm` on both sides, the frame is a choice of columns, listed by `cols`, of the
  -- Kronecker product of the adapted frame of `X` and the entrywise conjugate of that of `A`. Here
  -- `colMap .inl` lists the columns of the frame `l` and `colMap .inr` those of `k`.
  let colMap (x : Unit → Unit ⊕ Unit) : LineIndex n r → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n)
    | .inl (.inl (b, .inl i)) => (.inl (x b), .inr i)
    | .inl (.inl (b, .inr a)) => (.inl (x b), .inl (x a))
    | .inl (.inr (j, a)) => (.inr j, .inl (x a))
    | .inr (b, a) => (.inl (cond β (x b).swap (x b)), .inl (cond β (x a) (x a).swap))
  let signs : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ℤˣ :=
    (fun p : Unit × (n ⊕ Unit) ↦ (s ⊕ᵥ 1) p.2) ⊕ᵥ 1 ⊕ᵥ 1 ⊕ᵥ
      (1 ⊕ᵥ (fun p : r × Unit ↦ t p.1) ⊕ᵥ 1) ⊕ᵥ fun p : r × n ↦ s p.2
  let cols : (LineIndex n r ⊕ LineIndex n r) ⊕ r × n → ((Unit ⊕ Unit) ⊕ r) × ((Unit ⊕ Unit) ⊕ n) :=
    colMap .inl ⊕ᵥ colMap .inr ⊕ᵥ Prod.map .inr .inr
  have h_cols : Injective cols := by cases β <;> simp [cols, colMap, Injective]
  refine .of_eq_submatrix_mul (.mul (.of_stdForm fun p ↦ s' p.2)
    (hX.isOrthoIntegral.kronecker hA.isOrthoIntegral)) cols (.of_stdForm signs) ?_ h_cols
  rw [frameAt_lineTermSplitting]
  -- The matrix identity, block by block: every entry is a signed product of entries of the frames.
  cases β
  all_goals
    simp [cols, colMap, signs, ← ext_iff, stdForm, iAdelic, kCoord, lCoord, iCoord,
      Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    ac_nf
    grind

end TwoLineTerms

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.FiniteAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil representation of unitary pairs: finite action, sums, negation and change of point

This file studies the Weil representation `New.pairWeil` S T a b of a pair of unitary groups on
data on Hom(S,T). Here S and T are hermitian spaces of ranks n and n′, Hom(S,T) is the space of
n′ × n matrices, and θ denotes the theta functional. The file describes the action of finite points
on named data. It also describes the behaviour of the action and of θ when a space is split as a
sum, when the form of one space is negated, and when a point is moved.

## Main definitions and results

* `New.pairWeil_schrodingerOp_of_mem_supportedOn`: a pair supported on `A` and its conjugate
  (`New.Gf.supportedOn`) replaces `Ψ` by `Ψ (h⁻¹ · g)`, up to an explicit scalar.
* `New.pairWeil_schrodingerOp_of_mem`: an integral pair (`New.stdLevel`) moves `Ψ` and the vector
  together.
* `New.conj_weilMultiplier_of_eq_neg`, `New.exists_theta_negSource`: negation conjugates the
  multiplier and θ, up to a factor; `New.pairWeil_negSource`: it intertwines the actions of the pair
  once the characters are changed.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.weilMultiplier`: Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ), with d_τ the block of g_τ on the negative
  coordinates.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.
-/

noncomputable section

namespace New

/-!
## Action of finite points of a pair on named data

The action `New.pairWeil S T a b` of a pair `(g, h)`, finite or integral at `A`, on named data. Let
`A` be a set of finite places disjoint from its conjugate. A Schwartz–Bruhat function `Ψ` above `A`
(`New.IsSchwartzBruhat`) names the operator `(S.hom T).schrodingerOp A Ψ` on the space of data of
Hom(S, T).

* `New.pairWeil_eq_smul_of_projOn_eq`, `New.SiegelWeil.projOn_pairWeil`: the action on vectors that
  are vacua above `A` (fixed by `New.Space.projOn`).
-/

section PairFinite

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Kronecker _root_.Unitary _root_.Fintype _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.Space

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)}

/-! ### Supports, integrality and determinants -/

@[simp↓]
lemma onHom_snd_inv_mulVec {p : G E s × G E s'} (x : n' × n → 𝔸f E) :
    (G.onHom p).2⁻¹.val.val *ᵥ x = matrixToVec (p.2.2⁻¹.val.val * vecToMatrix x * p.1.2.val.val) :=
  kronecker_mulVec_eq_matrixToVec ..

@[simp]
lemma G.onHom_atPlace {p : G E s × G E s'} {w : FinPlace E} :
    ((onHom p).2.atPlace w).val = (p.2.2.atPlace w).val ⊗ₖ (p.1.2⁻¹.atPlace w).valᵀ := rfl

/-- If the finite parts of both members of a pair are supported on `A` and its conjugate, so is the
finite part of their image `x ↦ h x g⁻¹` under `G.onHom`. -/
@[simp↓]
lemma G.onHom_mem_supportedOn {A : Set (FinPlace E)} {p : G E s × G E s'}
    (hg : p.1.2 ∈ supportedOn n A) (hh : p.2.2 ∈ supportedOn n' A) :
    (onHom p).2 ∈ supportedOn (n' × n) A := by
  simp only [supportedOn, Subgroup.mem_iInf, MonoidHom.mem_ker] at hg hh ⊢
  exact fun w hw ↦ Units.ext (by simp [onHom_atPlace, hg w hw, hh w hw])

/-- If both members of a pair are integral at the place `w`, that is, lie in `localIntGL`, so is
their image under `G.onHom`. -/
@[simp]
lemma G.onHom_atPlace_mem {p : G E s × G E s'} {w : FinPlace E}
    (hg : p.1.2.atPlace w ∈ localIntGL n w) (hh : p.2.2.atPlace w ∈ localIntGL n' w) :
    (onHom p).2.atPlace w ∈ localIntGL (n' × n) w := by
  simp_all [mem_intGL, ← map_inv, ← Prod.snd_inv, mul_mem]

/-! ### Scalars and the finite multiplier -/

end

/-! ### The action on named data -/

end PairFinite

/-!
## Pairs under sums of spaces, negation of a form and change of point

* `New.negSource`: the change of coordinates `x ↦ (1, u⁻¹) x` from Hom(S⁻,T) to Hom(S,T), with
  u ∈ Ô of norm −1 and S⁻ = `S.neg` the space with the negated form; `negSource.map` pulls data
  on Hom(S,T) back to data on Hom(S⁻,T).
* `New.theta_boxProd_target`, `New.theta_boxProd_source`: θ of a product f ⊠ f' of data is
  θ(f)θ(f').
-/

section PairSumNegation

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.New.CoordChange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.New.Fock _root_.ComplexConjugate _root_.GRHReadable.New.Weil _root_.Int

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ}
  {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {S V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s} {g₁ : G E s₁}
  {g₂ : G E s₂}

/-! ### Sums -/

/-! ### Negation of the source -/

omit [WeilData E] in
@[simp]
lemma G.det_neg : g.neg.det = g.det := by simp [Subtype.ext_iff]

/-! ### Change of point -/

end PairSumNegation

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ShortIsotropicVectors
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Short isotropic vectors and means of theta functionals over isotropic subspaces

This file prepares the rapid decay of theta kernels under a support condition on Ψ, on the data
space of Hom(S, T), which carries the representation `New.pairWeil`. The datum v ⊗ Ψ ⊗ f₀ is
`integrated _ v (schrodingerOp _ P Ψ f₀)`, with v in Fock space, Ψ Schwartz–Bruhat above a set P
of finite places disjoint from its conjugate (`New.IsSchwartzBruhat`), and f₀ in the finite part
`New.Space.finitePart`. The argument is the one for cusp forms. At a point of large height the
lattice has a short isotropic vector, and θ is invariant under the rational maps of rank one
through it. The mean over the adelic maps of this kind vanishes by the support condition on Ψ
(`New.map_schrodingerOp_eq_zero_of_invariant`), and θ is close to this mean because the maps are
short (`New.Space.exists_norm_sub_subspaceMean_le`).

## Main definitions and results

* `New.Space.exists_short_isotropic`: If the height of `g` exceeds `2`, then the lattice of `S` at
  `g` contains a nonzero isotropic vector, written as a matrix with one column, of length at most
  `2 / height g` (`latticeBall`).
* `New.Space.exists_norm_sub_subspaceMean_le`: for vectors `z i` of the lattice at `g` of lengths
  at most `δ` spanning an isotropic subspace `Z`, a bounded functional invariant under the
  Heisenberg operators of `Z` is close, on data with finite part `f₀`, to its mean
  `New.Space.subspaceMean` over the adelic points of `Z` modulo the rational ones.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

namespace New

section KernelDecay

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.New.Heisenberg _root_.ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

/-! ### Rational matrices in adelic coordinates, short vectors -/

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-- The function x ↦ θ(ϱ(x)f) has the same value at a rational vector as at 0. -/
@[simp]
lemma apply_vecAtPoint (f : 𝒮 S) (γ : n → E) : f (S.vecAtPoint γ) = f 0 := by
  simp [← S.apply_vecAtPoint_add f γ 0]

/-! ### Supports -/

/-! ### Short isotropic vectors -/

end KernelDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaLiftConvergence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Growth of theta kernels and convergence of theta lifts

This file proves growth estimates for theta kernels `(g, h) ↦ θ (ω (g, h) φ)` on the product of
the adelic groups of two spaces `S` and `T`, for a representation `ω`, a functional `θ` and a
vector `φ`. Using reduction theory, it first bounds the norm of `ω (g₀, γ g)`, for fixed `g₀` and
a suitable rational translate `γ g`, by a power of the height `New.Space.height` of `g`. The lift
`New.Space.lift` of a function `y` integrates the kernel against `y g` over `[S] = Γ_S \ G_S`.
For `y` of rapid decay the lift converges, the lifts from `S` and from `T` are transposes of each
other, and the adjoint of the lift for the Petersson products is the descent.

## Main definitions and results

* `New.ThetaKernel.moderate_growth`: the kernel grows at most like a power of the heights
  `New.Space.height`.
* `New.ThetaKernel.integrable_theta_mul`, `New.ThetaKernel.liftBilin`,
  `New.ThetaKernel.exists_clm_lift`: for `y` of rapid decay (`New.Space.rapidFunctions`) the lift
  converges, is bilinear in `φ` and `y`, and is continuous in `φ`.
* `New.ThetaKernel.integral_mul_lift_eq_integral_mul_lift_swap`,
  `New.ThetaKernel.petersson_lift_eq_petersson_descent`: the lifts from `S` and from `T` are
  transposes of each other, and the descent is the adjoint of the lift.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

/-!
## Bounds on the operators of a theta kernel

Let `Θ` be a theta kernel (`New.ThetaKernel`) for spaces `S` and `V`, acting by ω on a Banach space.
-/

namespace New

/-! ## Convergence and adjointness of theta lifts of rapid functions -/

section Lift

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

namespace ThetaKernel

/-- The theta kernel for the pair `T`, `S`. It uses the representation `(h, g) ↦ ω (g, h)` of the
pair of groups in the other order, and the same functional `K.θ`. Its lifts are the transposed
lifts of `K`. -/
@[simps]
abbrev swap : ThetaKernel X T S where
  ω := K.ω.comp MulEquiv.prodComm.toMonoidHom
  θ := K.θ
  continuous := by
    simp
    fun_prop
  rat_mul := by simp_all [K.rat_mul]

end ThetaKernel

end Lift

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rapid decay of theta kernels of unitary dual pairs under support conditions

This file proves that the theta kernel `New.pairTheta` of the dual pair U(S) × U(T), acting on
data on Hom(S, T) through `New.pairWeil`, decays rapidly under support conditions on the finite
datum `Ψ`. The kernel is `(g, h) ↦ θ (ω (g, h) φ)`, with `g` in the adelic group of `S` and `h` in
that of `T`. At a point of large height the proof uses short pairs of rational matrices
(`New.IsShortPair`) and the rational maps of rank one `dᵢ ⟨cⱼ, ·⟩` that they span.
`New.modDatum S T 𝔪 Ψ v` is the datum `v ⊗ Ψ ⊗ vac` on `Hom(S, T)`, where `Ψ` is a function on
matrices modulo an ideal `𝔪` prime to its conjugate (`New.Modulus`), and `New.pairTheta` is its
theta kernel on `U(S) × U(T)`.

## Main definitions and results

* `New.pairTheta_decay_of_onto`: rapid decay of the theta kernel on U(T) when Ψ is supported on
  surjective maps.
* `New.pairTheta_decay_of_injective`: rapid decay of the theta kernel on U(S) when Ψ is supported on
  injective maps.
* `New.pairTheta_modDatum_decay`: suppose some place divides `𝔪` and `Ψ` is supported on left
  invertible matrices. Then the kernel decays rapidly in the height of `g`, with polynomial growth
  in the height of `h`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.
* `New.Modulus.liftFn`: A function Ψ of vectors modulo 𝔪 read on finite adelic vectors x: Ψ of the
  reduction of the components of x at the places dividing 𝔪 if these are integral, else 0.
* `New.Space.coordMatrix` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the coordinates
  `g⁻¹ x⁻¹ c` at an adelic point `g` of a matrix `c` over `E`.
* `New.Space.adelicPoints` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the span over the
  adeles of the adelic vectors of the elements of a subspace `Z` of `V`.

## Relation to the literature

Theta kernels of unitary dual pairs, with functoriality, seesaw, growth and rapid decay, are known.
Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, using small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1;
for decay, Kudla, Rallis, A regularized Siegel-Weil formula: the first term identity, Ann. Math. 140
(1994).
-/

noncomputable section

namespace New

section ModularDataDecay

open _root_.GRHReadable.New.Rows _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.IsLocalRing

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E)

/-- For a place w dividing 𝔪, the reduction map from O_E/𝔪 to the residue field at w. -/
noncomputable def Rows.modulusResidue {w : FinPlace E} (h : w ∈ 𝔪.places) :
    𝔪.ResidueRing →+* ResField w :=
  Ideal.Quotient.lift 𝔪.ideal (algebraMap (𝓞 E) (ResField w)) fun _ hx ↦
    algebraMap_ResField_eq_zero.2 (h hx)

@[simp]
lemma Rows.modulusResidue_reduction {w : FinPlace E} (h : w ∈ 𝔪.places) (x : Ô E) :
    modulusResidue 𝔪 h (𝔪.reduction x) = reduceAt w x :=
  𝔪.apply_reduction_eq_of_algebraMap x fun a ↦ by simp [modulusResidue]

end

end ModularDataDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelLaws
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities

This file proves the formal laws of the theta kernel θ^{S,T}_{a,b}[Ψ,P](g,h) =
`New.modKernel` S T a b 𝔪 Ψ P g h. Here S and T are spaces of ranks n and n′, and a and b are
characters of [U(1)]. Ψ is a function on n′ × n matrices over O_E/𝔪, and P is a polynomial whose
variables are indexed by an infinite place and a matrix position (row, column). The kernel is
`New.pairTheta` of the datum `New.modDatum`; the laws cover bilinearity, twisting, integral
translations, seesaw identities, negation, passing to a smaller ideal and relabelling.

## Main definitions and results

* `New.exists_conj_modKernel_eq_mul_modKernel_neg`, `New.exists_stdKernel_neg_left`: the complex
  conjugate of a kernel is a kernel for the negated first space, up to a factor of modulus one.
* `New.modKernel_mul_stdLevel_left`, `New.modKernel_mul_stdLevel_right`: right translation by the
  lattice stabiliser `New.stdLevel` acts on Ψ through its reduction `New.Modulus.reductionGL`, up to
  a scalar; `New.modDatum_factor`, `New.modKernel_factor`: passing to a smaller ideal.
* `New.modKernel_block_right`, `New.modKernel_sum_right`, `New.modKernel_sum_left`,
  `New.Rows.modKernelStdSpace_block`: seesaw identities, the kernel of a direct sum at block
  diagonal elements is a product; `New.stdKernel_sum_right`, `New.stdKernel_sum_left`: the same with
  standard characters; `New.stdKernel` S T 𝔪 is `New.modKernel` S T (stdChar s) (stdChar s') 𝔪, with
  s, s′ the signs of S, T.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄; `𝔪.ResidueRing` is O_E/𝔪 and `𝔪.places` the set of primes dividing 𝔪.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.negSource` (`Lib.Weil.DualPair.FiniteAction`): the change of coordinates x ↦ (1, u⁻¹) x from
  Hom(S⁻,T) to Hom(S,T); `negSource.map` pulls data on Hom(S,T) back to data on Hom(S⁻,T).

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

section KernelLaws

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Weil _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Modulus _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Pi _root_.Ideal.Quotient

variable {E : Type} [Field E] [CMType E]
  {n n' n₁ n₂ : Type _} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-- Reduction modulo 𝔪, as a homomorphism from the stabiliser of Ô^n in the finite adelic
unitary group to GL_n(O_E/𝔪). -/
def Modulus.reductionGL {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E) :
    stdLevel E n →* GL n 𝔪.ResidueRing := stdLevel.map n 𝔪.reduction

/-! ### Bilinearity, twisting, integral translations and seesaw identities -/

/-! ### Negation -/

/-! ### Passing to a smaller ideal -/

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

end New

end KernelLaws

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.Slices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real, named and finite slices of data in the mixed model of an adapted splitting

For a splitting `D` of `V` over `V₀` adapted at the point 1 in a basis `t` (`D.IsAdapted 1 t`), the
adelic mixed model separates into a real part and a finite part. Vectors named by a function `Φ` of
their components at finitely many finite places have slices that are scalar multiples of named
vectors when `Φ` factors in an adapted frame. For `Φ` standard in an integral frame, orthogonality
of characters then gives the source term explicitly.

## Main definitions and results

* `New.Space.Splitting.IsAdapted.mixedModel`: the mixed Schrödinger–Fock model v ↦ v[a]
  (`New.Fock.MixedModel`) at the infinite places that D induces.
* `New.Exchange.zeroTerm_integrated`: the zero term of v ⊗ f is v[0] ⊗ (zero term of f°).
* `New.Exchange.slice_integrated`: the slice at `(t⁻¹)ᴴ x` of v ⊗ f is the real slice of v at
  the real part of x tensored with the slice of f° at the finite part.
* `New.Exchange.ReadsAt.lift`: a chosen continuous additive section of the map `π` that reads the
  components at `S`.
* `New.Exchange.slice_localDatum`: if `Φ` factors in an adapted frame, a slice is a scalar times
  a named vector.
* `New.Exchange.adaptedFrame`: a base-adapted splitting gives, through `π`, an integral frame over
  `F` in three blocks.
* `New.Exchange.ReadsAt.homSlice_localDatum`: the source term of `v ⊗ Φ` for `Φ` that is standard
  in that frame at the matrices whose first block is `π` of the finite part of the given point.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1 for the hermitian form J of V, an isometry ι from V₀ orthogonal to both, and
  rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames has orthonormal columns at the infinite places and integral finite part.
* `New.𝔸`: The product of one copy of ℂ for each infinite place of E with the finite adeles 𝔸_f:
  the adele ring of E when E is totally complex.
* `New.Space.Splitting.slice`: the slice `f ↦ f[x]` at `x ∈ 𝔸^p`, a bounded map from 𝒮(V) to
  𝒮(V₀).
* `New.Exchange.IsBaseAdapted`: The adelic frame (l, k, ι) of the splitting has orthonormal columns
  at every infinite place and integral entries at every finite place.
* `New.Exchange.IntegralFrame`: An integral invertible matrix cut into column blocks (K I L), with
  its integral inverse cut into row blocks K′, I′, L′. `adaptedFrame h D` is the frame (k, ι, l) of
  an adapted splitting read through π.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## The real mixed model of an adapted splitting

Conventions: `New.Space.integrated V v f` = v ⊗ f is the integral of v(y) ϱ(y) f over the real
vectors y, so it puts the Fock vector v in place of the real vacuum. f° = `New.Space.projReal V f`
is the real vacuum projection.
-/

section AdaptedMixedModel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {t : GL p (𝔸 E)}

@[simp]
lemma scaleIdele_fst_apply_ne_zero (v : InfinitePlace E) : (scaleIdele E).val.1 v ≠ 0 :=
  Units.ne_zero _

/-- For a splitting adapted at `1`, the nonzero constant `c` such that the mixed term `D.slice x` at
`x` of the vacuum of `V` is `c * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`
(`slice_vacElem_eq_vacuumFactor_smul`). It is chosen from `IsAdapted.slice_omega_vacElem`. -/
noncomputable def vacuumFactor (h : D.IsAdapted 1 t) : ℂˣ :=
  Units.mk0 h.slice_omega_vacElem.choose h.slice_omega_vacElem.choose_spec.1

/-- The defining property of `vacuumFactor`: if the splitting `D` of `V` over `V₀` is adapted at
`1` in the basis `t`, the mixed term at `x` of the vacuum of `V` is
`vacuumFactor hD * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`, where `vacuumFn` is the standard
vacuum function on adelic vectors. -/
lemma slice_vacElem_eq_vacuumFactor_smul (hD : D.IsAdapted 1 t) (x : p → 𝔸 E) :
    D.slice x V.vacElem =
      ((vacuumFactor hD : ℂ) * (‖vacuumFn (t.valᴴ *ᵥ x)‖ : ℂ) ^ 2) • V₀.vacElem := by
  simpa [vacuumFactor] using hD.slice_omega_vacElem.choose_spec.2 x

/-- If `D` is adapted at `1`, two vectors `v` and `u` of the Fock space of `V₀` are equal as soon
as `V₀.integrated v` and `V₀.integrated u` (the operators `f ↦ v ⊗ f`) agree on all zero terms
`D.zeroTerm (V.projReal f)` of projections on the real vacuum of `V`. -/
lemma eq_of_integrated_zeroTerm_eq (hD : D.IsAdapted 1 t) {v u : fockSpace (realSigns E s₀)}
    (h_eq : ∀ f : 𝒮 V, V₀.integrated v (D.zeroTerm (V.projReal f)) =
      V₀.integrated u (D.zeroTerm (V.projReal f))) :
    v = u := by
  -- At the vacuum, whose zero term is a nonzero multiple of the vacuum of `V₀`, the hypothesis says
  -- that `V₀.integrated (v - u)` kills `V₀.vacElem`; now take inner products.
  have h_zeroTerm : D.zeroTerm V.vacElem = (vacuumFactor hD : ℂ) • V₀.vacElem := by
    simpa [← slice_zero, vacuumFn] using slice_vacElem_eq_vacuumFactor_smul hD 0
  have h_kill : V₀.integrated (v - u) V₀.vacElem = 0 := by
    simpa [h_zeroTerm, sub_eq_zero] using h_eq V.vacElem
  refine sub_eq_zero.1 (eq_zero_of_modelInner_self (?_ : fockInner (v - u) (v - u) = 0))
  simpa [h_kill, -map_sub] using
    (V₀.dataInner_integrated (v - u) (v - u) V₀.vacElem V₀.vacElem).symm

end AdaptedMixedModel

/-!
## The real part of the terms along a line in each space

`New.Exchange.lineTermReal` is the map of Fock spaces that the operator `New.Exchange.lineTerm`
induces at the infinite places: a slice of the real mixed model
`New.Space.Splitting.IsAdapted.mixedModel` of the splitting `New.Exchange.lineTermSplitting`, taken
at a point supported on the last coordinate.
-/

end New.Exchange

/-!
## The real slice of a datum in the mixed model

For an adapted splitting `D` of `X` into a hyperbolic part and `W₁` (`New.Space.Splitting`,
`New.Exchange.IsBaseAdapted`), a vector of the Fock space `New.PairFock` of the pair `(X, V)` is
read in the mixed model as a function of a matrix `x` with values in the Fock space of `(W₁, V)`.
-/

end
end GRHReadable
end


