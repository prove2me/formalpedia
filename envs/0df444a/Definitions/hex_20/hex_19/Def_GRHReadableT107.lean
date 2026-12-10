-- Prove2me | Definitions.hex_20.hex_19.Def_GRHReadableT107
-- name    : GRHReadableT107
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:31:07.945768+00:00
-- url     : https://prove2.me/theorems/201979bc-841a-5b70-819b-60c262027948
-- title:
--   Definitions bundle GRHReadableT107 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 153 declarations of that development: 53 definitions, 3 inductive types or structures, 6 instances and 91 theorems. The definitions and types are `GRHReadable.New.AlgHeckeChar.baseChange`, `GRHReadable.New.AlgHeckeChar.heckeChar`, `GRHReadable.New.AutChar.HasWeight.toAlgebraic`, `GRHReadable.New.AutChar.L`, `GRHReadable.New.AutChar.frobValue`, `GRHReadable.New.Exchange.invDifferentIdele`, `GRHReadable.New.Exchange.lineTermReal`, `GRHReadable.New.Exchange.localChar`, `GRHReadable.New.IsCommonCosetRep`, `GRHReadable.New.Kernel`, `GRHReadable.New.LevelPlaces`, `GRHReadable.New.LevelPlaces.LevelForm`, `GRHReadable.New.LevelPlaces.LevelForm.innerAt`, `GRHReadable.New.LevelPlaces.LevelForm.toSmoothForm`, `GRHReadable.New.LevelPlaces.placeAt`, `GRHReadable.New.Modulus.charOfTamePart`, `GRHReadable.New.Parameters.areaScale`, `GRHReadable.New.Parameters.chowlaSelbergUnit`, `GRHReadable.New.Parameters.cmCurve`, `GRHReadable.New.Parameters.cmPeriod`, `GRHReadable.New.Reduction.radicalElem`, `GRHReadable.New.Rows.liftMod`, `GRHReadable.New.Seesaw.flipSpace`, `GRHReadable.New.SiegelWeil.CompleteSplitting`, `GRHReadable.New.SiegelWeil.firstFrame`, `GRHReadable.New.SiegelWeil.frameChar`, `GRHReadable.New.SiegelWeil.frameWeight`, `GRHReadable.New.SiegelWeil.graphSplitting`, `GRHReadable.New.SiegelWeil.movedFrame`, `GRHReadable.New.SiegelWeil.normalisedTorus`, `GRHReadable.New.SiegelWeil.splitWeil`, `GRHReadable.New.Space.Splitting.IsAdapted.mixedModel`, `GRHReadable.New.Space.Splitting.homSlice`, `GRHReadable.New.Space.Splitting.homSource`, `GRHReadable.New.Space.heisenbergFinPart`, `GRHReadable.New.Space.lift`, `GRHReadable.New.Space.toAlgForm`, `GRHReadable.New.Space.toAlgFormFun`, `GRHReadable.New.ThetaKernel.liftBilin`, `GRHReadable.New.adeleOneOn` and 16 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic`, `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.Adelic.AutomorphicForms.UnipotentRadical`, `Lib.ClassField.Avatar.HeckeBaseChange`, `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.ClassField.HeckeCharacter.SplittingCharacters`, `Lib.ClassField.HeckeCharacter.TameModulus`, `Lib.GLn.SchurModule.SchurNorm`, `Lib.GaloisRep.BaseChange.CongruenceLevelMatching`, `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer`, `Lib.GaloisRep.Main.AllRanks`, `Lib.GaloisRep.WeightCongruence`, `Lib.General.Algebra.LevelModulus`, `Lib.SiegelWeil.Formula.LagrangianZeroTerms`, `Lib.SiegelWeil.Formula.WeilRange`, `Lib.SiegelWeil.RallisInner.Doubling`, `Lib.SiegelWeil.SingularForms.CentreCoefficients`, `Lib.SiegelWeil.SingularForms.UnimodularCoefficients`, `Lib.SiegelWeil.Tower.LineGaussSums`, `Lib.Weil.CompactLift.ThetaKernelDefs`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.DualPair.Flip`, `Lib.Weil.DualPair.KernelLaws`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.DualPair.WeilAction`, `Lib.Weil.Lift`, `Lib.Weil.MixedModel.Slices`, `Lib.Weil.Periods.DescentVanishing`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Derivatives.Vacuum.TightFrames`, `New.Determinant.Exchange.MatchingPartners`, `New.Determinant.Exchange.RemovingPlanes`, `New.Determinant.Exchange.TheoremForPartners`, `New.UpperBound.Seesaw.AdmissibleCombinations`.
--
--   **Imports.** It imports the bundles `GRHReadableT091` and `GRHReadableT092` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT126`, `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT130`, `GRHReadableT133`, `GRHReadableT134`, `GRHReadableT135`, `GRHReadableT136`, `GRHReadableT137`, `GRHReadableT138`, `GRHReadableT139`, `GRHReadableT140`, `GRHReadableT141` and `GRHReadableT143`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-! ### Forms of type `e` -/

/-- For a hermitian space `V` over the CM field `E` with signs `s`, let `F` be a function on the
unitary group `G E s` that is a form of type `e`, where `e` is a function on the archimedean group
`GInf E s`. Being a form of type `e` means `F` is automorphic, bounded, and fixed by right
convolution with `e` when `e` is integrable. Then the complex conjugate `star F` is a form of type
`star e`. -/
theorem IsForm.conj (h : V.IsForm e F) : V.IsForm (star e) (star F) := by
  refine ⟨h.toIsAutomorphic.conj, h.bounded.imp (by simp), fun h_int ↦ funext fun g ↦ ?_⟩
  have h_fix : realConv e F = F := h.realConv_eq ((starL' ℝ).integrable_comp_iff.1 h_int)
  simpa [realConv, ← integral_conj] using congrArg (starRingEnd ℂ) (congrFun h_fix g)

end New.Space

end Petersson

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For a character a of [U(1)] and a finite index set of size n, the character a·υ^⌊n/2⌋ of [U(1)],
where υ is restricted to the norm-one ideles (`upsilonU1`). -/
def rankTwist (n : Type*) [Fintype n] : AutChar E := a * upsilonU1 ^ (Fintype.card n / 2)

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

section ModulusKernel

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Space

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n n' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

/-- The theta kernel `(g, h) ↦ θ (ω_{a,b} (g, h) f)` on the product of the adelic unitary groups
of `S` and `T`, for the datum `f = modDatum S T 𝔪 Ψ v` given by a function `Ψ` on matrices modulo
`𝔪` and the Fock vector `v` of the polynomial `P`; `a` and `b` are the characters that twist
the action. -/
def modKernel (a b : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s → G E s' → ℂ :=
  fun g h ↦
    pairTheta S T a b (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) P)) (g, h)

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

/-- Two elements of `Ô E` with the same components at the primes dividing `𝔪` have the same
reduction modulo `𝔪`. -/
lemma reduction_congr {x y : Ô E} (hxy : ∀ w : FinPlace E, w ∈ 𝔪.places → x.val w = y.val w) :
    𝔪.reduction x = 𝔪.reduction y := by
  -- `x - y` vanishes on `𝔪.places` and `𝔪.generator` is `1` elsewhere, so `𝔪.generator` divides
  -- `x - y` in `Ô E`.
  have h_eq : (x - y : 𝔸f E) = 𝔪.generator * (idem 𝔪.placesᶜ * (x - y : 𝔸f E)) := by
    ext w
    by_cases hw : w ∈ 𝔪.places <;> simp [hw, hxy, generator_apply_of_notMem]
  rw [← sub_eq_zero, ← map_sub, reduction_eq_zero_iff_generator_inv_mul_mem,
    AddSubgroupClass.coe_sub, h_eq, Units.inv_mul_cancel_left]
  exact mul_mem (idem_mem_Ô _) (sub_mem x.2 y.2)

/-! ### Lifting functions modulo `𝔪` -/

end

/-! ### The primitive character modulo `𝔪` -/

end New.Modulus

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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

attribute [local simp] _root_.GRHReadable.New.pairing_mem_smoothInvariants
variable (B) in
/-- For a σ-sesquilinear B invariant under the weight κ action of U(J)(E), this is the pairing (φ,
φ') ↦ ∫ B(φ(g), φ'(g)) dg of forms on the definite space V, over Γ\G_f with vol K₀ = 1. -/
def smoothPairing
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v') :
    V.forms κ →ₛₗ[σ] V.forms κ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id ℂ)
    (fun φ φ' ↦ classIntegral V.Γf (stdLevel E n) fun g ↦ B (φ.val g) (φ'.val g))
    -- The integral is additive on smooth invariant functions, so this is σ-sesquilinear.
    (fun φ₁ φ₂ ψ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)
    (fun φ ψ₁ ψ₂ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)

end SmoothFormPairing

end New

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

section WeightParameter

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

lemma hcParameter_strictAnti {w : Φ} : StrictAnti (hcParameter κ e N w) :=
  strictAnti_nat_of_succ_lt (by grind [hcParameter])

variable [DecidableEq Φ]

/-! ### Positions in the decreasing order -/

/-! ### Consequences of `New.IsHCParam` -/

section

omit [DecidableEq Φ]

lemma IsHCParam.injective (h : IsHCParam κ e l) (w : Φ) : (l w).Injective := (h w).1

/-- Here `hcParameter κ e N w p` = 2μ_p + N − 1 − 2p is entry p of twice μ + ρ in rank N, for the
highest weight μ_p = e_w + Σ_{p<h<N} κ_w(h) at the place `w`. If `l` lists twice the Harish-Chandra
parameter of `(κ, e)` in some order, then `l w i` is the entry of `hcParameter` at the position of
`i` in the decreasing order of `l w`, that is, the number of `j` with `l w i < l w j`. -/
lemma IsHCParam.eq_hcParameter (h : IsHCParam κ e l) (w : Φ) (i : n) :
    l w i = hcParameter κ e (Fintype.card n) w (decreasingPosition (l w) i) := by
  -- Write `l w j` as entry `v j` of the strictly decreasing sequence `hcParameter`. Then `v` is a
  -- bijection onto `Fin (card n)` that reverses the order, so `v i` is the position
  -- `decreasingPosition` of `i`.
  choose v hv using show ∀ j : n, ∃ p : Fin (card n), l w j = hcParameter κ e (card n) w p by
    simpa [Fin.exists_iff] using (h w).2
  have hv_inj : v.Injective := fun j k hjk ↦ h.injective w (by rw [hv j, hv k, hjk])
  have hv_bij : v.Bijective := (bijective_iff_injective_and_card v).2 ⟨hv_inj, by simp⟩
  have h_position : decreasingPosition (l w) i = v i := by
    rw [decreasingPosition, ← Fin.card_Iio (v i)]
    exact card_bijective v hv_bij (by simp [hv, hcParameter_strictAnti.lt_iff_gt])
  rw [h_position, hv]

/-- For a parameter `l` of `(κ, e)` and every natural number `c`, the vector `l w` satisfies
`New.HCParam.HasGap c`: its entries are distinct and of the parity of `card n - 1`, and the gap
condition is empty as all signs are `1`. -/
lemma IsHCParam.hasGap (h : IsHCParam κ e l) (w : Φ) (c : ℕ) : (l w).HasGap c where
  injective := h.injective w
  parity i := by grind [h.eq_hcParameter, hcParameter]
  gap _ _ := nofun

/-- Let `κ` give column multiplicities at each place w (κ_w(h) columns of height h) and let `e` give
an integer e_w at each w, and suppose l is twice the Harish-Chandra parameter of the weight (κ, e).
Then for signs all 1, the entry at i of `New.HCParam.lowestKType` of l_w equals e_w + Σ_{p<h<|n|}
κ_w(h), where p is the number of j with l_w(j) > l_w(i). Here `New.HCParam.lowestKType` is the
highest weight of the lowest K-type, with K = U(n). The sum is `New.diagramWeight` at (w, p), with
`rankAt` giving the rank |n| at every place. -/
lemma IsHCParam.lowestKType_eq (h : IsHCParam κ e l) (w : Φ) (i : n) :
    (l w).lowestKType i =
      e w + diagramWeight (rankAt fun _ : Φ ↦ n) κ (w, decreasingPosition (l w) i) := by
  -- With `p = decreasingPosition (l w) i` we have `2ρ_i = card n - 1 - 2 * p` and
  -- `l w i = 2λ_p + 2ρ_i`, so `(l w i + 2ρ_i) / 2 - 2ρ_i = λ_p`.
  let twoRho_i : ℤ := #{j : n | l w j < l w i} - #{j : n | l w i < l w j}
  have h_lowest : (l w).lowestKType i = (l w i + twoRho_i) / 2 - twoRho_i := by
    simp [HCParam.lowestKType, paramAddRho, twoRho, twoRho_i]
  have h_count : #{j : n | l w j < l w i} + #{j : n | l w i < l w j} + 1 = card n :=
    card_lt_add_card_gt_add_one (h.injective w) i
  grind [h.eq_hcParameter w i, hcParameter, decreasingPosition]

end

variable [DecidableEq n]

/-- Let `κ` give column multiplicities at each place w (κ_w(h) columns of height h) and let `e` give
an integer e_w at each w; together (κ, e) is the weight whose entry at position p of place w is
e_w + Σ_{p<h<|n|} κ_w(h). Suppose l is twice the Harish-Chandra parameter of (κ, e)
(`New.IsHCParam`), and take x in the product over w of U(n) = U(diag 1). Then the matrix coefficient
⟨v⁺, ρ(x)v⁺⟩ at the highest vector v⁺ = `New.highestVector` is ∏_w conj ψ_{l_w}(x_w), where
ρ = `New.conjWeylRep` is the representation on coordinate vectors of weight (κ, e),
ψ = `New.HCParam.dsCoeff` and ⟨·,·⟩ = `New.gramForm`. -/
lemma IsHCParam.gramForm_conjWeylRep_eq_dsCoeff (h : IsHCParam κ e l) (x : Φ → USign 1) :
    gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x (highestVector κ l)) =
      ∏ w : Φ, conj ((l w).dsCoeff (x w)) := by
  -- `f w` orders the indices by decreasing `l w`, and `y` is the entrywise conjugate of `x`.
  choose f hf using fun w : Φ ↦ exists_equiv_decreasingPosition (h.injective w)
  let y (w : Φ) : GL n ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x w)
  -- On the compact group, `conj dsCoeff` is `weightMinors` for the highest weight, taken at `y`.
  have h_psi (w : Φ) : conj ((l w).dsCoeff (x w)) =
      weightMinors (fun i : n ↦ e w + diagramWeight (rankAt fun _ : Φ ↦ n) κ (w, f w i)) (y w) := by
    have h_weight : (l w).lowestKType = fun i : n ↦
        e w + diagramWeight (rankAt fun _ : Φ ↦ n) κ (w, f w i) := by
      simp [funext (h.lowestKType_eq w), hf]
    have h_conj : ((x w : GL n ℂ) : Matrix n n ℂ).conjTranspose.transpose = y w := rfl
    rw [dsCoeff_of_mem_maxCompactU (h.hasGap w 0) (by simp [mem_maxCompactU]), h_weight,
      conj_weightMinors, ← weightMinors_transpose, h_conj]
  -- The coefficient is the product of these minors, as `conjWeylRep` acts by `weylRep` at `y`.
  have h_act (v : WeylIndex n κ → ℂ) :
      conjWeylRep κ e (s := 1) x v = (weylRep κ e y).mulVec v := rfl
  rw [gramForm_apply, star_highestVector, h_act]
  simp only [h_psi, highestVector, hf]
  exact weylRep_coeff_eq_prod_weightMinors (n := fun _ : Φ ↦ n) f y

/-- If l is twice the Harish-Chandra parameter of (κ, e), the product over w of the formal degrees
`New.HCParam.formalDegree` of l_w for the compact group U(n) equals the dimension of the
representation of weight (κ, e), the number of elements of its basis `New.WeylIndex`. The formal
degree is the reciprocal of the mean of the squared modulus of `New.HCParam.dsCoeff`.

This is a case of the Schur orthogonality relations, for one matrix coefficient of the
representation of weight (κ, e) of a product of compact groups U(n). -/
lemma IsHCParam.prod_formalDegree (h : IsHCParam κ e l) :
    ∏ w : Φ, (l w).formalDegree = Fintype.card (WeylIndex n κ) := by
  -- Schur orthogonality at the highest vector, a unit vector: the mean of the squared modulus of
  -- its matrix coefficient is the reciprocal of the dimension. The coefficient is the conjugate of
  -- `∏ w, (l w).dsCoeff`, and `dsCoeff` at `x⁻¹` is the conjugate of `dsCoeff` at `x`.
  have h_coeff_inv (x : Φ → USign 1) :
      gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x⁻¹ (highestVector κ l)) =
        ∏ w : Φ, (l w).dsCoeff (x w) := by
    simp only [h.gramForm_conjWeylRep_eq_dsCoeff, Pi.inv_apply, dsCoeff_inv (h.hasGap _ 0),
      conj_conj]
  have h_mean : ∫ x : Φ → USign (1 : n → ℤˣ), ∏ w : Φ, (‖(l w).dsCoeff (x w).val‖ : ℂ) ^ 2 =
      (card (WeylIndex n κ) : ℂ)⁻¹ := by
    have h_schur : ∫ x : Φ → USign (1 : n → ℤˣ),
        gramForm (highestVector κ l) (conjWeylRep κ e x (highestVector κ l)) *
          gramForm (highestVector κ l) (conjWeylRep κ e x⁻¹ (highestVector κ l)) =
          (card (WeylIndex n κ) : ℂ)⁻¹ := by
      simp [schur_orthogonality, gramForm_highestVector_self h.injective]
    simpa [h_coeff_inv, h.gramForm_conjWeylRep_eq_dsCoeff, ← prod_mul_distrib, conj_mul'] using
      h_schur
  -- The integral splits over the places, and each factor is the reciprocal of `formalDegree`.
  have h_split : ((∏ w : Φ, (l w).formalDegree⁻¹ : ℝ) : ℂ) =
      ∫ x : Φ → USign (1 : n → ℤˣ), ∏ w : Φ, (‖(l w).dsCoeff (x w).val‖ : ℂ) ^ 2 := by
    simp [formalDegree, ← integral_fintype_prod_eq_prod, ← integral_complex_ofReal, volume_pi]
  refine inv_injective (ofReal_injective ?_)
  simpa [← prod_inv_distrib] using h_split.trans h_mean

end New

end WeightParameter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurNorm
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norm bound for Schur matrices and basic facts on the weight representations

Let `S(z) = New.schur κ z` be the Schur matrix of rectangular complex matrices `z τ` of size
`n' τ × n τ`, assuming `New.FitsRanks n n' κ`. Let `G` and `G'` be the integral Gram matrices
`New.weylGram` for `n` and for `n'`. The file gives a formula for `S(w)ᴴ G' S(z)` and bounds the
norm of `S(z)` for these forms. It then proves base change, integrality and invariance of the Gram
pairing for the matrices `New.weylRep` and the action `New.Space.weightRep` of the rational unitary
group of `New.stdSpace`.

## Main definitions and results

* `New.GL.schur_conjTranspose_weylGram_schur`: `S(w)ᴴ G' S(z) = ∏ det(wᴴ z) ^ d · G S(wᴴ z)`, with
  `d = New.schurDetExp n n' κ` the number of columns of height `#(n τ)` if `#(n τ) < #(n' τ)`, and
  `0` otherwise.
* `New.weylNormSq_schur_le`: there are numbers `ρ τ i ≥ 0` (in the proof, the squares of the sorted
  singular values). Their sum over `i < #(n τ)` is at most the sum of the squared absolute values of
  the entries of `z τ`. The Schur matrix multiplies the squared norm by at most the product of the
  `ρ τ i`, to the powers given by the weight `New.diagramWeight`.
* `New.stdSpace_weightRep_apply`, `New.map_weightRep`: γ acts by `New.weylRep` at the matrices
  Φ_τ(γ̄), also after a ring map σ out of ℂ. Here Φ_τ is the embedding that the CM type chooses at
  τ.
* `New.gramForm_conjWeylRep`, `New.gramForm_map_weightRep`: the Gram pairing `New.gramForm` is
  invariant under the compact unitary groups, and under rational γ after any ring endomorphism σ of
  ℂ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.conjWeylRep`: The action of ∏_τ U(s) on coordinate vectors of weight κ by `New.weylRep` at
  the complex conjugate matrices; `New.Space.weightRep` is its restriction to rational points.

## Relation to the literature

Known result: The contravariant form on Weyl's lattice, the Fischer product, and irreducibility
under U(n). This file treats only the contravariant form: its adjoint formula, its invariance under
U(n), and a bound of operator norms by singular values. Source: Jantzen, Representations of
Algebraic Groups, 2nd ed. 2003; Goodman, Wallach, Symmetry, Representations, and Invariants, 2009,
ch. 5; Howe, Perspectives on invariant theory, 1995.
-/

/-!
## Adjoint formula for Schur matrices and the norm bound

The Hermitian forms are `New.weylNormSq` (`ξ ↦ re (ξ* G ξ)`), and `z τ` has size `n' τ × n τ`.
`New.FitsRanks n n' κ` is assumed: `#(n τ) ≤ #(n' τ)`, and `κ τ` has no column of height strictly
between the two.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.MatrixOrder _root_.GRHReadable.New.«GL» _root_.Complex

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}

/-- The adjoint formula: let `w`, `z` be families of complex `n' τ × n τ` matrices, and assume
`FitsRanks n n' κ`: at each `τ`, `#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`. Let
`G` and `G'` be the integer Gram matrices `weylGram` for `n` and `n'`, taken in `ℂ`, and let
`S = schur κ` be the Schur matrix map between the Weyl coordinate spaces for `n` and `n'`. Then
`S(w)ᴴ G' S(z) = (∏ τ, det ((w τ)ᴴ z τ) ^ d τ) • G S(wᴴ z)`, where `d τ = schurDetExp n n' κ τ` is
`κ τ (#(n τ))` if `#(n τ) < #(n' τ)` and `0` otherwise. -/
lemma GL.schur_conjTranspose_weylGram_schur (hF : FitsRanks n n' κ)
    (w z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    (schur κ w)ᴴ * ((weylGram n' κ).map (Int.cast : ℤ → ℂ) * schur κ z) =
      (∏ τ : Φ, ((w τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ) •
        (weylGramOver * schur κ fun τ : Φ ↦ (w τ)ᴴ * z τ) := by
  -- Apply both sides to a vector `ξ`. By `vecMul_schur_eq_iff` and `toPoly_schur` the claim becomes
  -- an identity of polynomials: substituting `zᵀ` and then the conjugate `w'` of `w` is
  -- substituting `zᵀ * w'`, which multiplies `D` by the product of determinants.
  refine ext_iff_mulVec.mpr fun ξ ↦ ?_
  let w' (τ : Φ) : Matrix (n' τ) (n τ) ℂ := (w τ).map (starRingEnd ℂ)
  let D : MatrixPoly ((τ : Φ) × n τ) ℂ := detPow ℂ n (schurDetExp n n' κ)
  have h_sub : rowSubst w' (rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n κ ξ * D)) =
      (∏ τ, ((w' τ)ᵀ * z τ).det ^ schurDetExp n n' κ τ) •
        (rowSubst (fun τ ↦ (z τ)ᵀ * w' τ) (toPoly n κ ξ) * D) := by
    have h_det (τ : Φ) : ((z τ)ᵀ * w' τ).det = ((w' τ)ᵀ * z τ).det := by
      rw [← det_transpose, transpose_mul, transpose_transpose]
    simp [D, rowSubst_rowSubst, h_det]
  -- Rewritten by `vecMul_schur_eq_iff` and `nablaCombination_weylGramOver_mulVec`, the two sides
  -- applied to `ξ` are the two sides of `h_sub` (with `rowSubst` of the product split).
  simpa [conjTranspose, hF, transpose_map, vecMul_schur_eq_iff,
    nablaCombination_weylGramOver_mulVec, ← mulVec_mulVec, mulVec_transpose, smul_mulVec] using
    h_sub

end New

/-!
## Base change, integrality and invariant metric of weight representations

`New.weylRep κ e g` is ∏_τ det(g_τ)^e_τ times the Schur matrix of g.
-/

section WeightRepBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Units

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {T R S : Type} [CommRing R] [CommRing S] [Fintype T] [DecidableEq T]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ)

/-- Base change: applying a ring map f entrywise to the matrices g_τ applies f entrywise to the
matrix `New.weylRep` κ e g (∏_τ det(g_τ)^{e_τ} times the Schur matrix of g). -/
lemma weylRep_map {κ : T → ℕ → ℕ} {e : T → ℤ} (f : R →+* S) (g : T → GL n R) :
    weylRep κ e (fun τ : T ↦ GeneralLinearGroup.map f (g τ)) = (weylRep κ e g).map f := by
  -- `coe_units_zpow` is left out: with it this simp call does not close the goal.
  exact ext (by simp [weylRep, schur_map, ← map_zpow, Units.smul_def, f.map_det, -coe_units_zpow])

/-- The component at the infinite place w of the rational embedding of γ, as a matrix, is γ with
the embedding Φ_w chosen by the CM type applied to its entries. -/
lemma stdSpace_ratEmbed_apply (w : NumberField.InfinitePlace E) :
    (((stdSpace E n).ratEmbed γ).1 w).val.val = (Φ w).mapMatrix γ := by
  -- `erw`: the rational embedding is a composite of equivalences, and the subtype literal it
  -- produces only matches `Subtype.coe_mk` after unfolding them.
  erw [Subtype.coe_mk]
  aesop

/-- On the definite space `New.stdSpace`, γ acts by `New.weylRep` at the family of matrices
Φ_τ(γ̄). -/
lemma stdSpace_weightRep_apply :
    (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((Φ τ).comp conj) γ) *ᵥ v := by
  refine congrArg (fun g ↦ weylRep κ e g *ᵥ v) ?_
  ext
  simp [stdSpace_ratEmbed_apply, starRingEnd_apply (R := E)]

/-- The Gram pairing on coordinate vectors of weight κ is invariant under the product of the
compact groups U(n), acting in weight (κ, e). -/
lemma gramForm_conjWeylRep {κ : T → ℕ → ℕ} {e : T → ℤ} (x : T → USign 1) (ξ η : WeylIndex n κ → ℂ) :
    gramForm (n := n) (conjWeylRep κ e x ξ) (conjWeylRep κ e x η) = gramForm ξ η := by
  -- `conjWeylRep` acts through the entrywise conjugates `g τ` of the `x τ`, again unitary.
  let g (τ : T) : Matrix n n ℂ := (x τ : Matrix n n ℂ).map conj
  have h_unitary (τ : T) : (g τ)ᴴ * g τ = 1 := by
    simpa [U.map, g] using mem_U.mp (U.map conj (by simp) rfl (x τ)).prop
  have h_det (τ : T) : (g τ).det * conj (g τ).det = 1 := by
    simpa [mul_comm] using congrArg det (h_unitary τ)
  have h_rep (ζ : WeylIndex n κ → ℂ) :
      conjWeylRep κ e x ζ = (∏ τ, (g τ).det ^ e τ) • schur κ g *ᵥ ζ := by
    simp [conjWeylRep, weylRep, Units.smul_def, g]
  -- The determinant factor has absolute value one.
  have h_factor : (∏ τ, (g τ).det ^ e τ) * ∏ τ, conj (g τ).det ^ e τ = 1 := by
    simp [← Finset.prod_mul_distrib, ← mul_zpow, h_det]
  -- By `GL.schur_conjTranspose_weylGram_schur` the Schur matrix of unitary matrices keeps the Gram
  -- matrix.
  have h_gram : (schur κ g)ᴴ * ((weylGram _ κ).map (↑) * schur κ g) = (weylGram _ κ).map (↑) := by
    simp [GL.schur_conjTranspose_weylGram_schur .refl, h_unitary]
  simp [h_rep, gramForm, star_mulVec, dotProduct_mulVec, h_gram, ← mul_assoc, h_factor]

/-- After a ring map σ out of ℂ, γ acts by `New.weylRep` at the matrices σ(Φ_τ(γ̄)). -/
lemma map_weightRep (σ : ℂ →+* R) (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) :
    σ ∘ (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((σ.comp (Φ τ)).comp conj) γ) *ᵥ σ ∘ v := by
  ext
  simp [stdSpace_weightRep_apply, σ.map_mulVec, weylRep_map]

/-- The Gram pairing of the σ-conjugates of two coordinate vectors, σ a ring endomorphism of ℂ,
is unchanged when a rational unitary matrix γ acts on both vectors first. -/
lemma gramForm_map_weightRep (σ : ℂ →+* ℂ) (γ : U (stdSpace E n).J) (u v : WeylIndex n κ → ℂ) :
    gramForm (σ ∘ (stdSpace E n).weightRep κ e γ u) (σ ∘ (stdSpace E n).weightRep κ e γ v) =
      gramForm (σ ∘ u) (σ ∘ v) := by
  -- The images `x τ` of `γ` under the embeddings `σ ∘ Φ τ` are unitary, and after `σ` the element
  -- `γ` acts as `x` does in `conjWeylRep`, because embeddings of the CM field commute with
  -- conjugation.
  let x (τ : NumberField.InfinitePlace E) : USign (1 : n → ℤˣ) :=
    U.map (σ.comp (Φ τ)) (by simp) (by simp [stdSpace]) γ
  have h_rep (w : WeylIndex n κ → ℂ) :
      σ ∘ (stdSpace E n).weightRep κ e γ w = conjWeylRep κ e x (σ ∘ w) := by
    rw [map_weightRep]
    refine congrArg (fun g ↦ weylRep κ e g *ᵥ σ ∘ w) ?_
    ext τ i j
    exact map_star_complex (σ.comp (Φ τ)) _
  rw [h_rep, h_rep, gramForm_conjWeylRep]

end New

end WeightRepBasic
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on standard definite spaces as algebraic forms

On a standard definite space (`New.Space.IsStd`: all signs `1` and point `x = 1`), this file
identifies automorphic forms with smooth algebraic forms. Let `ρ = New.conjWeylRep κ e` be the
representation of the compact group `G_∞` of weight `(κ, e)`, `d` its dimension, and
`v⁺ = New.highestVector` its highest unit vector when `l` matches the weight. An algebraic form
`φ` (`New.AlgForm`, vector valued on `G_f`) gives `φ♮ = New.ofAlgForm l s φ` with
`φ♮ (x, g) = ⟨v⁺, ρ(x⁻¹) φ(g)⟩`. The inverse map sends a form `y` to
`y♭ g = d ∫ y(x, g) ρ(x) v⁺ dx`. This file also writes integrals over `Γ \ G` as class sums over
`Γ \ G_f`.

## Main definitions and results

* `New.Space.toAlgForm`: the two maps are inverse between forms of type `New.typeKernel l` (fixed by
  `realConv k y (x, g) = ∫ k(z) y(xz, g) dz` for `k = typeKernel l 1`, which is
  `z ↦ d ⟨v⁺, ρ(z) v⁺⟩`) and smooth algebraic forms, by Schur orthogonality, when `l` matches the
  weight (`New.IsHCParam`).
* `New.Space.toAlgForm_formRep`, `New.Space.algFormEquiv`, `New.hasHeckePolynomial_toAlgForm_iff`:
  the equivalence commutes with `G_f`, so it respects levels and Hecke eigenvalues.
* `New.Space.integral_eq_classIntegral_of_isLevel`,
  `New.Space.integral_mul_eq_classIntegral_toAlgFormFun`, `New.Space.integral_mul_eq_classIntegral`:
  integrals over `Γ \ G`, in particular against `φ♮`, as class sums `New.classIntegral` over
  `Γ \ G_f`.
* `New.Space.classSum_gramForm_eq_mul_petersson`: for two algebraic forms that transform under a
  level by one character with values of finite order, the class sum of their Gram pairings is a
  multiple of the Petersson product of the associated functions.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), for the signs s, at the infinite places and 1 at the finite places.
* `New.Space.IsAutomorphic`: a function on `G = G_∞ × G_f` that is continuous, left invariant under
  rational points and right invariant under an open subgroup of `G_f`.
* `New.algFormCoeff s L φ`: the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`; it is `New.ofAlgForm l s φ` for
  `L = ⟨v⁺, ·⟩`, where `⟨·, ·⟩ = New.gramForm`.
* `New.stdLevelIndex K`: the index `[stdLevel : K ∩ stdLevel]` in the standard level
  `stdLevel = New.stdLevel E n`; a level (`New.IsLevel K`) is an open subgroup `K ≤ stdLevel`.
* `New.classIntegral Γ K f`: the integral of `f` over `Γ \ G_f` for `vol K = 1`, as a finite sum; in
  this file `Γ = New.stdRatPoints`, the rational points of the standard space.

## Relation to the literature

Known result: algebraic modular forms as functions on the adelic group. For the source see
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.DiscreteSeries

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
  {V : Space E n s} {φ : AlgForm n κ e}

/-- The matrix `conjWeylMatrix κ e x` depends continuously on the archimedean point `x`. -/
lemma continuous_conjWeylMatrix (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (s : n → ℤˣ) : Continuous fun x : GInf E s ↦ conjWeylMatrix κ e x := by
  -- Column `b` is the image of the `b`-th basis vector under `conjWeylRep κ e x`.
  refine continuous_matrix fun a b ↦ ?_
  have h_entry (x : GInf E s) :
      conjWeylMatrix κ e x a b = conjWeylRep κ e x (Pi.single b 1) a :=
    (congrFun (Matrix.mulVec_single_one (conjWeylMatrix κ e x) b) a).symm
  simp only [h_entry]
  exact (continuous_apply a).comp (continuous_conjWeylRep (Pi.single b 1))

namespace Space

/-! ### The maps `φ ↦ φ♮` and `y ↦ y♭` -/

/-- The coefficient of a translated algebraic form is the translated coefficient:
`algFormCoeff` turns `algFormRep κ e a` into right translation by `(1, a)`. -/
lemma algFormCoeff_algFormRep (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) (a : Gf E n) (g : G E s) :
    algFormCoeff s L (algFormRep κ e a φ) g = algFormCoeff s L φ (g * (1, a)) := by
  -- The archimedean component is unchanged, and `algFormRep` translates `φ` on the right by `a`.
  simp [algFormCoeff_apply]

variable (φ) in
/-- Let V be standard and φ an algebraic form of weight (κ, e) (so its stabiliser under right
translation is open). For every linear functional L, the function g ↦ L(ρ(g_∞⁻¹) φ(g_f)) on G
(`New.algFormCoeff`) is automorphic. -/
lemma isAutomorphic_algFormCoeff [hV : V.IsStd] {L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ} :
    V.IsAutomorphic (algFormCoeff s L φ) := by
  induction hV
  obtain ⟨φ_open, φ_rat⟩ := φ.property
  let K : OpenSubgroup (Gf E n) := ⟨rightStabilizer φ.val, φ_open⟩
  -- `φ` is fixed by the right translations in a neighbourhood of `1`, so it is locally constant
  have φ_cont : Continuous φ.val := (isLocallyConstant_of_eventually_mul K.mem_nhds_one).continuous
  refine ⟨?_, ?_, K, fun k hk ↦ by simp [hk _, algFormCoeff_apply]⟩
  · -- `(x, g) ↦ ρ(x⁻¹) φ(g)` is a continuous matrix applied to a continuous vector
    exact L.continuous_on_pi.comp
      (((continuous_conjWeylMatrix κ e 1).comp continuous_fst.inv).matrix_mulVec φ_cont.snd')
  · -- a rational `γ` moves `φ` by its archimedean component, which cancels against `ρ(x⁻¹)`
    rintro _ ⟨γ, rfl⟩ g
    have h_rat : φ.val (((stdSpace E n).ratEmbed γ).2 * g.2) =
        weightRep κ e (stdSpace E n) γ (φ.val g.2) := φ_rat γ g.2
    simp [algFormCoeff_apply, weightRep, h_rat]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {κ : InfinitePlace E → ℕ → ℕ}
  {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} in
variable (κ e l) in
/-- The function `y♭` on `G_f` attached to a function `y` on the definite group:
`y♭ g = d ∫ y (x, g) • x v` over `G_∞`, where `d` is the dimension of the Weyl module, `x` acts by
`conjWeylRep` and `v` is the highest vector. -/
def toAlgFormFun (y : G E (1 : n → ℤˣ) → ℂ) (g : Gf E n) : WeylIndex n κ → ℂ :=
  ∫ x : GInf E (1 : n → ℤˣ),
    (card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e (s := 1) x (highestVector κ l)

/-- If `y` is automorphic on the standard space, then `y♭ = toAlgFormFun κ e l y` is an algebraic
form: its stabiliser is open and it is equivariant under rational points. -/
lemma toAlgFormFun_mem_algForm {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : (stdSpace E n).IsAutomorphic y) : toAlgFormFun κ e l y ∈ AlgForm n κ e := by
  obtain ⟨hy_cont, hy_rat, K, hK⟩ := hy
  refine ⟨?_, fun γ g ↦ ?_⟩
  · -- An open subgroup `K` fixing `y` lies in the stabiliser of `y♭`, which is therefore open.
    exact isOpen_mono (H₁ := K.1) (fun k hk g ↦ by simp [toAlgFormFun, ← hK k hk ⟨_, g⟩]) K.2
  · -- Translate the integral over `G_∞` by `γ` and use the invariance of `y` under `γ`.
    calc toAlgFormFun κ e l y ((stdSpace E n).embFin γ * g)
      _ = ∫ x, (card (WeylIndex n κ) * y ((stdSpace E n).ratEmbed γ * (x, g))) •
            conjWeylRep κ e (((stdSpace E n).ratEmbed γ).1 * x) (highestVector κ l) :=
        (integral_mul_left_eq_self _ ((stdSpace E n).ratEmbed γ).1).symm
      _ = ∫ x, weightRep κ e (stdSpace E n) γ
            ((card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e x (highestVector κ l)) := by
        simp [hy_rat _ ⟨γ, rfl⟩, weightRep]
      _ = weightRep κ e (stdSpace E n) γ (toAlgFormFun κ e l y g) :=
        (weightRep κ e (stdSpace E n) γ).toContinuousLinearMap.integral_comp_comm
          integrable_of_compactSpace

/-- Let `l` be twice the Harish-Chandra parameter of the weight `(κ, e)`. The convolution over
`G_∞` of a continuous `y` with `typeKernel l 1` is `(x, g) ↦ ⟨v, x⁻¹ y♭(g)⟩`, where `v` is the
highest vector and `y♭ = toAlgFormFun κ e l y`. -/
lemma realConv_typeKernel (h : IsHCParam (n := n) κ e l) {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : Continuous y) (g : G E (1 : n → ℤˣ)) :
    realConv (typeKernel l 1) y g =
      gramForm (highestVector κ l) (conjWeylRep κ e g.1⁻¹ (toAlgFormFun κ e l y g.2)) := by
  obtain ⟨x, g⟩ := g
  -- `typeKernel l 1` is the dimension times the matrix coefficient at `v`.
  have h_kernel (z : GInf E (1 : n → ℤˣ)) : typeKernel l 1 z = card (WeylIndex n κ) *
      gramForm (highestVector κ l) (conjWeylRep κ e z (highestVector κ l)) := by
    simp [h.prod_formalDegree, h.gramForm_conjWeylRep_eq_dsCoeff, ← Complex.ofReal_prod,
      typeKernel, dsKernel, Finset.prod_mul_distrib, -card_pi]
  let L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ := gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x⁻¹
  symm
  calc L (toAlgFormFun κ e l y g)
      = ∫ z, L ((card (WeylIndex n κ) * y (z, g)) • conjWeylRep κ e z (highestVector κ l)) :=
        (L.toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace).symm
    _ = ∫ z, L ((card (WeylIndex n κ) * y (x * z, g)) •
          conjWeylRep κ e (x * z) (highestVector κ l)) :=
        (integral_mul_left_eq_self _ x).symm
    _ = realConv (typeKernel l 1) y (x, g) := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp [L, h_kernel, mul_assoc, mul_comm (y (x * z, g))]

/-- Let `l` be twice the Harish-Chandra parameter of `(κ, e)` and `ψ` an algebraic form of weight
`(κ, e)`. Then `(ψ♮)♭ = ψ`. Here `ψ♮ = ofAlgForm l 1 ψ` is the function `g ↦ ⟨v⁺, ρ(g_∞⁻¹) ψ(g_f)⟩`
on the group of the standard space, with `v⁺` the highest vector for `l`. For a function `y` on that
group, `y♭ = toAlgFormFun κ e l y` is `g ↦ d ∫_{G_∞} y(x, g) ρ(x) v⁺ dx`, with `d` the dimension of
the Weyl module and `ρ = conjWeylRep`. -/
lemma toAlgFormFun_ofAlgForm (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    toAlgFormFun κ e l (ofAlgForm l 1 ψ) = ψ.val := by
  -- Schur orthogonality at the unit vector `v = highestVector κ l`, one coordinate at a time.
  funext g a
  let v : WeylIndex n κ → ℂ := highestVector κ l
  have h_cont : Continuous (ofAlgForm l 1 ψ) :=
    ((stdSpace E n).isAutomorphic_algFormCoeff ψ).continuous
  have h_int (b : WeylIndex n κ) : Integrable fun x : GInf E (1 : n → ℤˣ) ↦
      ((card (WeylIndex n κ) * ofAlgForm (κ := κ) l 1 ψ (x, g)) • conjWeylRep κ e x v) b :=
    integrable_of_compactSpace (by fun_prop (disch := simp))
  calc toAlgFormFun κ e l (ofAlgForm l 1 ψ) g a
    _ = card (WeylIndex n κ) * ∫ x, LinearMap.proj (R := ℂ) a (conjWeylRep κ e (s := 1) x v) *
          gramForm v (conjWeylRep κ e x⁻¹ (ψ.1 g)) := by
      rw [toAlgFormFun, eval_integral h_int, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [v, algFormCoeff_apply, Pi.smul_apply, smul_eq_mul, LinearMap.proj_apply]
      ring
    _ = ψ.1 g a := by
      rw [schur_orthogonality, gramForm_highestVector_self fun w ↦ (h w).1, mul_one,
        LinearMap.proj_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 card_ne_zero)]

/-- Let `V` be standard (all its signs `s` are +1 and its point is the identity matrix) and `l`
twice the Harish-Chandra parameter of `(κ, e)`. For every algebraic form `ψ`, the function
`ofAlgForm l s ψ`, g ↦ ⟨v⁺, ρ(g_∞⁻¹) ψ(g_f)⟩, is a form of type `typeKernel l s`. That kernel is the
product over the infinite places of the formal degree times the conjugate discrete series
coefficient. That is, this function is automorphic, bounded and fixed by convolution with that
kernel over `G_∞`. -/
lemma isForm_ofAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    V.IsForm (typeKernel l s) (ofAlgForm l s ψ) := by
  -- `V.IsStd` leaves only the standard space: `s = 1` and the point is the identity.
  induction hV
  have h_aut : (stdSpace E n).IsAutomorphic (ofAlgForm l 1 ψ) :=
    (stdSpace E n).isAutomorphic_algFormCoeff ψ
  refine ⟨h_aut, (h_aut.mem_rapidFunctions fun _ _ ↦ rfl).2.bounded, fun _ ↦ funext fun g ↦ ?_⟩
  rw [realConv_typeKernel h h_aut.continuous, toAlgFormFun_ofAlgForm h, algFormCoeff_apply]

/-! ### The equivalence and its equivariance -/

variable (V) in
/-- On a standard space, for `l` twice the Harish-Chandra parameter of `(κ, e)`, the forms of type
`typeKernel l s` are the smooth algebraic forms of weight `(κ, e)`. This is the inverse `y ↦ y♭` of
`φ ↦ φ♮ = ofAlgForm l s φ`, which is injective as `(φ♮)♭ = φ`, and surjective as `y = (y♭)♮`. -/
def toAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) :
    V.Form (typeKernel l s) ≃ₗ[ℂ] AlgForm n κ e :=
  .symm <| .ofBijective ((ofAlgForm l s).codRestrict _ (isForm_ofAlgForm h)) <| by
    induction hV
    refine ⟨fun φ ψ h_eq ↦ Subtype.ext ?_, ?_⟩
    · rw [← toAlgFormFun_ofAlgForm h φ, ← toAlgFormFun_ofAlgForm h ψ]
      exact congrArg (toAlgFormFun κ e l) (congrArg Subtype.val h_eq)
    rintro ⟨y, hy⟩
    let φ : AlgForm n κ e := ⟨toAlgFormFun κ e l y, toAlgFormFun_mem_algForm hy.toIsAutomorphic⟩
    refine ⟨φ, Subtype.ext ?_⟩
    calc ofAlgForm l 1 φ = realConv (typeKernel l 1) y :=
          funext fun g ↦ (realConv_typeKernel h hy.continuous g).symm
      _ = y := hy.realConv_eq integrable_of_compactSpace

/-- Let `V` be a standard space and `l` twice the Harish-Chandra parameter of `(κ, e)`. Let `y` be a
form of type `typeKernel l s` on `V`, and let `φ = V.toAlgForm h y` be its algebraic form of weight
`(κ, e)`. Then `ofAlgForm l s φ` gives `y` back: `y(g) = ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩`, with `v⁺` the
highest vector for `l`. -/
lemma ofAlgForm_toAlgForm [V.IsStd] (h : IsHCParam (n := n) κ e l)
    (y : V.Form (typeKernel l s)) :
    ofAlgForm l s (V.toAlgForm h y) = y :=
  congrArg Subtype.val ((V.toAlgForm h).left_inv y)

/-- For `l` twice the Harish-Chandra parameter of `(κ, e)`, the isomorphism `New.Space.toAlgForm`
from forms of type `typeKernel l s` on a standard space to smooth algebraic forms of weight
`(κ, e)` commutes with right translation by `G_f`. -/
@[local simp]
lemma toAlgForm_formRep [V.IsStd] (h : IsHCParam (n := n) κ e l) (a : Gf E n)
    (y : V.Form (typeKernel l s)) :
    V.toAlgForm h (V.formRep (typeKernel l s) a y) = algFormRep κ e a (V.toAlgForm h y) := by
  -- Apply the inverse `ofAlgForm`, which commutes with right translation.
  apply (V.toAlgForm h).symm.injective
  refine (LinearEquiv.symm_apply_apply _ _).trans (Subtype.ext (funext fun g ↦ ?_))
  calc y.1 (g * (1, a)) = ofAlgForm l s (V.toAlgForm h y) (g * (1, a)) :=
      (congrFun (ofAlgForm_toAlgForm h y) _).symm
    _ = ofAlgForm l s (algFormRep κ e a (V.toAlgForm h y)) g :=
      (algFormCoeff_algFormRep _ a g).symm

/-! ### Integrals over the quotient as class sums -/

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.MvPolynomial _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.GRHReadable.New.«GL» _root_.GRHReadable.Finset _root_.Finset

section
section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [DecidableEq n]

/-! ### Places and letters -/

variable (E) in
/-- Two finite families of finite places of E, called the chosen places and the places of the
twist, all distinct, none of them conjugate to itself or to another. -/
structure LevelPlaces where
  /-- The index set of the chosen places. -/
  ChosenIndex : Type
  /-- The index set of the places of the twist. -/
  TwistIndex : Type
  /-- There are finitely many chosen places. -/
  [fintypeChosen : Fintype ChosenIndex]
  /-- There are finitely many places of the twist. -/
  [fintypeTwist : Fintype TwistIndex]
  /-- The chosen places. -/
  chosenPlace : ChosenIndex → FinPlace E
  /-- The places of the twist. -/
  twistPlace : TwistIndex → FinPlace E
  /-- No place of either family equals another place or the conjugate of one. -/
  apart : IsConjApart (chosenPlace ⊕ᵥ twistPlace)

end

/-! ### Forms of a level and the class sum metric -/

end

namespace LevelPlaces

attribute [instance] fintypeChosen fintypeTwist apart

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

/-- The family of all places of `P`: the chosen places and the places of the twist, indexed by the
disjoint union of the two index sets. -/
abbrev placeAt : P.ChosenIndex ⊕ P.TwistIndex → FinPlace E := P.chosenPlace ⊕ᵥ P.twistPlace

end

section Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : LevelPlaces E)
  (H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))) (χ : H →* ℂ)
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)

/-- The space of algebraic forms of weight (κ, e) on the standard definite space on which the level
cut out by H at the places of S acts through the character χ. -/
def LevelForm : Type :=
  levelSpace (algFormRep κ e) (levelOf S.placeAt H) (χ.comp (levelOf.reduction S.placeAt H))
  deriving AddCommGroup, Module ℂ, Module ℚ

-- An algebraic form is read as a function on the finite adelic points.
instance instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex : CoeFun (S.LevelForm H χ κ e) fun _ ↦ Gf E n → WeylIndex n κ → ℂ := ⟨(·.val.val)⟩

end Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- An algebraic form of level H on the standard definite space, viewed as a smooth form, that is, a
form with open stabiliser under right translation. -/
def LevelForm.toSmoothForm : S.LevelForm H χ κ e →ₗ[ℂ] (stdSpace E n).forms (κ, e) :=
  Submodule.subtype _

/-- For an automorphism σ of ℂ, the pairing sending (φ, φ') to σ⁻¹ of the class sum of
conj(σ φ(g))ᵀ G (σ φ'(g)), with G the integral Gram matrix of weight κ. -/
@[irreducible]
def LevelForm.innerAt :
    S.LevelForm H χ κ e →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (↑σ : ℂ →+* ℂ))]
      S.LevelForm H χ κ e →ₗ[ℂ] ℂ :=
  -- the Gram form with `σ⁻¹ ∘ conj ∘ σ` as conjugation is invariant by `gramForm_map_weightRep`
  ((stdLevelIndex (levelOf S.placeAt H) : ℂ) •
      smoothPairing
        (toLinearMapₛₗ₂' ℂ (RingHom.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ)) (RingHom.id ℂ)
          (weylGramOver (κ := κ)))
        fun γ u v ↦
          σ.injective (by simpa [Int.cast_comm, toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
            mulVec, mul_sum] using gramForm_map_weightRep σ γ u v)).compl₂
    (toSmoothForm (χ := χ)) ∘ₛₗ toSmoothForm (χ := χ) (e := e)

end InnerProduct

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.UnipotentRadical
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The mean along a unipotent radical vanishes; reduction in the radical

This file defines the adelic unipotent radical `New.unipotentRadical` of the stabiliser of the
span of the columns of an isotropic adelic matrix. A bounded continuous function that is fixed by
right convolution with a cusp kernel `e` (`New.IsCuspKernel`) and invariant under the rational
points of the radical, of finite covolume, has mean zero along the radical. From this it derives a
bound by the oscillation for such functions. It also gives the matrix algebra for the reduction
step, `New.Reduction.radicalElem` and `New.Reduction.IsIntBounded`, which moves an adelic point of a
unipotent radical close to `1` by a rational element.

## Main definitions and results

* `New.Space.integral_unipotentRadical_eq_zero`: the mean along the radical vanishes.
* `New.unipotentRadical`: the points `g` of the adelic unitary group that fix the span `A` of the
  columns of `a` pointwise and satisfy `uᴴ J (g v) = uᴴ J v` for all `u`, `v` in `A^⊥`, where
  `J = stdForm E s`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places (in the coordinates x⁻¹ X this
  form is the adelic matrix `stdForm E s`); `V.Γ` is its group of rational points in the adelic
  group G = G_∞ × G_f, and `V.move g` has the point xg.
* `New.realConv`: R(k)F(g) = ∫ k(x) F(gx) dx over G_∞ (`New.GInf`, one copy of U(diag s) for each
  infinite place of E), for k on G_∞ and F on G.
* `New.IsCuspKernel`: a minimal idempotent for convolution on G_∞ that decays polynomially and is
  reproduced by a compactly supported function.
* `New.dilationGroup a`: the pairs (g, c) such that g is the scalar c on the columns of a and
  wᴴ J (g v) = wᴴ J v for all v, w orthogonal to these columns.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.Cuspidality` for sources.
-/

/-! ## The mean along a unipotent radical vanishes -/

/-!
## Unipotent radical elements and bounded adelic matrices

Algebra for the reduction step, which moves an adelic point of a unipotent radical close to `1` by a
rational element. The algebra is done for square matrices over a commutative ring `R` with
involution and a hermitian unit `J`.

* `New.Reduction.IsIntBounded`: adelic matrices that are integral at the finite places and of
  operator norm at most `r` at the infinite ones, with the behaviour of the bound under `star`,
  multiples, products and differences.
-/

section UnipotentReduction

open _root_.RightActions _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup

namespace New.Reduction

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
  {J a y e : Matrix n n R}

/-- The matrix `1 + 2 (T - Tᴴ - Tᴴ J T) J`. If `J` is hermitian and `T = w aᴴ` with
`aᴴ J a = aᴴ J w = 0`, it is `exp (2 S) = 1 + 2 S + 2 S²` for `S = (T - Tᴴ) J`, which has `S³ = 0`;
it preserves `J`, fixes `a` and acts trivially on `a^⊥ / a`. -/
noncomputable def radicalElem (J T : Matrix n n R) : Matrix n n R :=
  1 + 2 * ((T - Tᴴ - Tᴴ * J * T) * J)

-- In this namespace `simp` unfolds `New.Reduction.radicalElem`.
attribute [scoped simp] radicalElem

end New.Reduction

end UnipotentReduction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- The restriction to U(1)(𝔸) of the splitting character υ of the Weil data has weight 1 at
every infinite place and trivial tame part. -/
instance upsilonU1_hasWeight : upsilonU1.HasWeight (E := E) 1 1 where
  finite_ramification := by simp
  apply_eq _ h := (υ_unit _ ⟨h, star_mem_Ô h⟩).trans (by simp [MulChar.one_apply])

/-- For every integer z, υ^z on U(1)(𝔸) has weight z at every infinite place and trivial tame
part. -/
instance hasWeight_upsilonU1_zpow (z : ℤ) :
    (upsilonU1 ^ z : AutChar E).HasWeight (fun _ : InfinitePlace E ↦ z) 1 := by
  -- `z • 1` is the constant weight `z`, and `1 ^ z = 1`.
  have h_zpow : (upsilonU1 ^ z : AutChar E).HasWeight (z • 1) 1 := by
    simpa only [one_zpow] using upsilonU1_hasWeight.zpow z
  exact h_zpow.of_weight_eq (funext fun _ ↦ by simp)

/-- For every natural number n, υ^n on U(1)(𝔸) has weight n at every infinite place and trivial tame
part. -/
instance hasWeight_upsilonU1_pow (n : ℕ) :
    (upsilonU1 ^ n : AutChar E).HasWeight (fun _ : InfinitePlace E ↦ (n : ℤ)) 1 :=
  hasWeight_upsilonU1_zpow n

/-- If μ has weight e and tame part ψ, then μ·υ^n has weight n + e and tame part ψ. -/
instance _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow [h : μ.HasWeight e ψ] (n : ℕ) :
    (μ * upsilonU1 ^ n).HasWeight (fun v : InfinitePlace E ↦ (n : ℤ) + e v) ψ := by
  have h_mul : (μ * upsilonU1 ^ n).HasWeight (e + fun _ ↦ (n : ℤ)) ψ := by
    simpa only [mul_one] using h.mul (hasWeight_upsilonU1_pow n)
  exact h_mul.of_weight_eq (funext fun _ ↦ add_comm _ _)

/-- If μ has weight e and tame part ψ, and n is a finite type with #n elements, then the character
μ·υ^⌊#n/2⌋ (`New.rankTwist μ n`) has weight e + ⌊#n/2⌋ at every infinite place and tame part ψ. -/
instance _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist [h : μ.HasWeight e ψ] {n : Type*}
    [Fintype n] :
    (rankTwist μ n).HasWeight (fun v : InfinitePlace E ↦ ((Fintype.card n / 2 : ℕ) : ℤ) + e v) ψ :=
  h.mul_upsilonU1_pow (Fintype.card n / 2)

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

variable {E}

/-! ### Reading the components at a set of places -/

/-- The multiplicative character of ∏_{w∈P} E_w that is t ↦ ξ(t)|t|^{k/2} on invertible
elements, t read as an idele, and 0 on the others. -/
def localChar (ξ : HeckeChar E) (k : ℤ) : MulChar (∀ i : P, LocField i.1) ℂ :=
  MulChar.ofUnitHom <|
    ∏ i : P,
      (ξ.finPart.comp (locIdele i) *
          MonoidHom.toHomUnits
            { toFun (t : (LocField i.1)ˣ) := (√‖t.1‖ : ℂ)
              map_one' := by simp
              map_mul' := by simp } ^ k).comp (Units.map (evalMonoidHom _ i))

/-! ### Units at the places of P -/

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change of U(1) and Hecke characters, their L-functions and parallel twists

Let `E` be a CM field with CM type `Φ`. A character `ν` of `U(1)(𝔸)` trivial on rational points
gives by base change the Hecke character `x ↦ ν(x / x̄)` of `E`. For `e ≠ 0` and `S` finite, its
`L`-function without the factors at `S ∪ S̄` does not vanish at real `s ≥ 1`. Algebraic Hecke
characters are also base changed along the norm.

## Main definitions and results

* `New.AutChar.L`: the Euler product of the base change, without the factors at `S ∪ S̄`.
* `New.AutChar.HasWeight.L_ne_zero`: for `e ≠ 0` and `S` finite, this `L`-function does not vanish
  at real `s ≥ 1`.
* `New.AutChar.HasWeight.toAlgebraic`: the algebraic Hecke character
  `ν(x / x̄) υ(x)^{-k} |x|^{j - k/2}`, with `υ` the splitting character of `New.SplittingChar`.
* `New.Variety.exists_twist_algHeckeChar`: twisting ρ by ω, controlled at the places w where ω is
  unramified and its type is one natural number d. The twist is by χ^d·μ, with χ the cyclotomic
  character and μ the ℓ-adic avatar of ω|·|^(−d), whose type vanishes over w.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.HeckeChar`: The group of unitary Hecke characters of E: continuous circle-valued characters
  of the idele group trivial on principal ideles.
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.heckeCoeff` φ S: the value of φ at the chosen uniformiser at v for v outside S, and 0 for v
  in S; `New.eulerProd` a is the Euler product ∏_v (1 - a_v q_v^(-s))⁻¹.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne`,
`Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Global.CMSplittingCharacters`
for sources.
-/

noncomputable section

namespace New

/-!
## Base change of U(1) characters: L-function and algebraicity

Conventions: `ν.HasWeight e ψ` says that `ν` has weight `e` at infinity and tame part `ψ` (one
character `ψ w` of each residue field). `star` is complex conjugation, also on places. `χ.finPart`
is the restriction to finite ideles, and `χ.atUniformizer w` is the value at the chosen uniformiser
at `w`.
-/

section AutCharLFunction

open _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Real _root_.GRHReadable.New.Variety

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} (ν : AutChar E)

lemma WeilData.charUnramifiedAt_upsilon [SplittingChar E] (v : FinPlace E) :
    CharUnramifiedAt υ.finPart v := by
  simp_all [CharUnramifiedAt, HeckeChar.finPart, upsilon_eq_atUniformizer_zpow v]

/-- The Euler product of the character `x ↦ ν (x / x̄)` of `E`, without the factors at `S ∪ S̄`.
It is the partial Hecke `L`-function if `S ∪ S̄` contains the ramified places. -/
def AutChar.L (S : Set (FinPlace E)) : ℝ → ℂ :=
  eulerProd (heckeCoeff ν.baseChange.finPart (Set.conjClosure S))

namespace AutChar.HasWeight

variable {ν} {S : Set (FinPlace E)}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

/-- Let `ν` have weight `e`. At an idele `y` with finite part `1`, the Hecke character
`y ↦ ν(y / ȳ) υ(y) ^ (-k)` takes the value `∏ w, (y_w / |y_w|) ^ (2 e_w - k)`. -/
lemma baseChange_mul_upsilon_zpow_inv_apply [WeilData E] (k : ℤ) (y : (𝔸 E)ˣ)
    (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - k) := by
  let z : (NumberField.InfinitePlace E → ℂ)ˣ := y.map (MonoidHom.fst _ (𝔸f E))
  have hy : y = z.map (MonoidHom.inl _ (𝔸f E)) := Units.ext (Prod.ext rfl hy_fin)
  let u (w : NumberField.InfinitePlace E) : ℂ := z.val w / ‖z.val w‖
  have hu_ne (w : NumberField.InfinitePlace E) : u w ≠ 0 := by
    simpa [u] using (z.isUnit.apply w).ne_zero
  -- At infinity the base change has type `2 e` and `υ` has type `1`.
  have h_base : (ν.baseChange.val y : ℂ) = ∏ w, u w ^ (2 * e w) := by
    simpa [hy] using h.baseChange_apply_inf z
  have h_upsilon : (υ.val y : ℂ) = ∏ w, u w :=
    υ_unit y (by simp [show y.map (MonoidHom.snd _ (𝔸f E)) = 1 from Units.ext hy_fin])
  calc ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ)
      = (ν.baseChange.val y : ℂ) / (υ.val y : ℂ) ^ k := by
        cases k <;> simp [div_eq_mul_inv]
    _ = ∏ w, u w ^ (2 * e w) / u w ^ k := by
        rw [h_base, h_upsilon, ← prod_zpow, prod_div_distrib]
    _ = ∏ w, u w ^ (2 * e w - k) := prod_congr rfl fun w _ ↦ (zpow_sub₀ (hu_ne w) ..).symm

/-- Let `ν` have weight `e ≠ 0` and some tame part, and let `S` be finite. Then the `L`-function of
`x ↦ ν(x / x̄)` without the factors at `S ∪ S̄` does not vanish at any real `s ≥ 1` (at `s = 1`
its value is the limit from the right, see `New.eulerProd`). -/
lemma L_ne_zero (hS : S.Finite) (he : e ≠ 0) {s : ℝ} (hs : 1 ≤ s) : ν.L S s ≠ 0 := by
  -- The square of the base change has a nonzero type at infinity, so it is not trivial.
  exact h.isHeckeOfType.eulerProd_ne_zero hS.conjClosure
    ((h.isHeckeOfType.pow 2).ne_one (by positivity)) hs

/-- If the tame part `ψ` of `ν` is trivial at `w` and at `w̄`, the base change of `ν` is unramified
at `w`. -/
lemma charUnramifiedAt (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    CharUnramifiedAt ν.baseChange.finPart w := by
  -- By `exists_baseChange_finPart_locIdele` the value at a local unit `x` is `ψ w` at the reduction
  -- of `x / x̄`, a unit.
  intro x hx
  obtain ⟨h_int, h_eq⟩ := h.exists_baseChange_finPart_locIdele hψ_star x fun _ ↦ hx
  ext
  simp [h_eq, MulChar.one_apply, hψ_w]

include hψ_w hψ_star

variable [WeilData E] (k j : ℤ)

open scoped _root_.Classical in
/-- For a character ν of U(1)(𝔸) of weight e, the algebraic Hecke character ν(x/x̄) υ(x)^{−k}
|x|^{j−k/2}, of infinity type j + e − k on the CM type, j − e on its conjugate. -/
def toAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 2 * j - k)
    (m :=
      fun σ ↦
        j +
          if σ = Φ (NumberField.InfinitePlace.mk σ) then
            e (NumberField.InfinitePlace.mk σ) - k
          else
            -e (NumberField.InfinitePlace.mk σ))
    (by simp +arith)
    ((ν.baseChange * (υ ^ k)⁻¹).isHeckeOfType_finPart fun z ↦ by
      -- The type at infinity is `2 * e w - k = (j + (e w - k)) - (j - e w)`.
      rw [h.baseChange_mul_upsilon_zpow_inv_apply k _ rfl]
      refine prod_congr rfl fun w _ ↦ ?_
      congr 1
      simp +arith)

/-- The algebraic character made from `ν` is unramified at `w` if the tame part of `ν` is trivial at
`w` and at `w̄` (the section hypotheses `hψ_w`, `hψ_star`). -/
lemma charUnramifiedAt_toAlgebraic : CharUnramifiedAt (h.toAlgebraic k j).val.fst w := by
  -- The three factors `baseChange ν`, `υ` and the absolute value are each trivial on a local unit
  -- `u`.
  intro u hu
  ext
  simp [toAlgebraic, h.charUnramifiedAt hψ_w hψ_star u hu, charUnramifiedAt_upsilon w u hu, hu]

end AutChar.HasWeight

end AutCharLFunction

/-!
## Base change of algebraic Hecke characters and twists of parallel type

An element ω of `New.AlgHeckeChar` E is a pair (θ, n). Here θ = ω.1.1 is a character of the finite
ideles with open kernel, n = ω.1.2.toAdd is its type, and θ(x) = ∏_σ σ(x)^(−n_σ) on E^×.
`New.GaloisRep.IsSphericalAbove` ρ R J w P says that above w, ρ is unramified or crystalline, its
jump multiplicities are related to J by R, and P kills every geometric Frobenius.
-/

section HeckeTwist

variable {E K₀ : Type _}
  {ℓ : ℕ} [Field E] [EmbeddedNumberField E] [Field K₀] [NumberField K₀] [ThePrime ℓ]

open _root_.Polynomial _root_.GRHReadable.New.GaloisRep _root_.Units _root_.Fintype _root_.GRHReadable.New.Period

/-- For the norm from `E` to `K₀`: `∏ s, s (N x) ^ n s = ∏ σ, σ x ^ n (σ|K₀)`, the products running
over the complex embeddings of `K₀` and of `E`. -/
lemma prod_norm_zpow [Algebra K₀ E] (x : E) (n : (K₀ →+* ℂ) → ℤ) :
    ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x) ^ n s =
      ∏ σ : E →+* ℂ, σ x ^ n (σ.comp (algebraMap K₀ E)) := by
  classical
  -- Group the `σ` by their restriction `s`; the norm is the product over the `σ` that extend `s`.
  rw [← prod_fiberwise fun σ : E →+* ℂ ↦ σ.comp (algebraMap K₀ E)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  let s_algebra : Algebra K₀ ℂ := s.toAlgebra
  let extensions : {σ : E →+* ℂ // σ.comp (algebraMap K₀ E) = s} ≃ (E →ₐ[K₀] ℂ) :=
    { toFun σ := ⟨σ.val, RingHom.congr_fun σ.prop⟩
      invFun τ := ⟨τ, τ.comp_algebraMap⟩ }
  rw [show s (Algebra.norm K₀ x) = ∏ τ : E →ₐ[K₀] ℂ, τ x from Algebra.norm_eq_prod_embeddings ..,
    ← Finset.prod_zpow]
  exact (prod_equiv extensions _ (fun τ ↦ τ x ^ n s)
    fun σ ↦ congrArg (fun t ↦ σ.val x ^ n t) σ.prop).symm

/-- Base change `ω ∘ N` to `E` of an algebraic Hecke character `ω` of `K₀`; its exponent at an
embedding `σ` of `E` is that of `ω` at `σ|K₀`. -/
noncomputable def AlgHeckeChar.baseChange [Algebra K₀ E] (ω : AlgHeckeChar K₀) :
    AlgHeckeChar E where
  val :=
    (ω.1.1.comp (Units.map (adeleNorm K₀ E)),
      Multiplicative.ofAdd fun σ ↦ ω.1.2.toAdd (σ.comp (algebraMap K₀ E)))
  property := by
    refine ⟨ω.2.1.preimage (by fun_prop), fun x ↦ ?_⟩
    -- On a principal idele the norm of ideles is the norm of the fields.
    calc
      (ω.1.1 (map (adeleNorm K₀ E) (principalIdele x)) : ℂ)
      _ = ω.1.1 (principalIdele (x.map (Algebra.norm K₀))) :=
        congrArg (fun y ↦ (ω.1.1 y : ℂ)) (map_adeleNorm_principalIdele x)
      _ = ∏ s : K₀ →+* ℂ, s (Algebra.norm K₀ x.1) ^ (-ω.1.2.toAdd s) := ω.2.2 _
      _ = _ := prod_norm_zpow x.1 _

@[fun_prop]
lemma Selmer.continuous_cyclotomicCharIn :
  Continuous (cyclotomicCharIn (Γ := Gal(Ω/E)) (PadicAlgCl ℓ) Ω ℓ) :=
  (continuous_algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).units_map.comp (continuous_cyclotomicChar ℓ)

end HeckeTwist

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting characters

Here a pair of spaces is indexed by two characters `ν_S`, `ν_T` of `[U(1)]`; one can also use
splitting characters `χ_S`, `χ_T`. The two descriptions agree: `ν ↦ ν.spaceChar k`, the Hecke
character `y ↦ ν(y / ȳ) υ(y)⁻ᵏ` (with `υ` the splitting character from `WeilData`), is a bijection
onto the splitting characters of rank `k` (`HeckeChar.isSplitting_iff`). Here `divStar` is the map
`y ↦ y / ȳ` from the ideles onto the norm-one ideles `unitary (𝔸 E)`. The file also gives the rules
for products, inverses and hyperbolic planes, the character of `[U(1)]` that gives the power of `υ`
by minus the signature of a space, and the splitting characters of a pair with one character.

## Relation to the literature

Known result: splitting characters of a CM extension, described through Hilbert's Theorem 90.
Source: Harris–Kudla–Sweet (1996), §1.
-/

noncomputable section

namespace New

open _root_.GRHReadable.New.WeilData _root_.Fintype

variable {E : Type} [Field E] [CMType E]

variable [WeilData E]

namespace AutChar

variable {ν ν' : AutChar E} {χ : HeckeChar E} {k l : ℕ}

/-- The splitting character of `ν * ν'` at rank `k + l` is the product of those of `ν` at rank `k`
and of `ν'` at rank `l`, as for an orthogonal sum of spaces. -/
lemma spaceChar_mul : (ν * ν').spaceChar (k + l) = ν.spaceChar k * ν'.spaceChar l := by
  rw [spaceChar, map_mul, pow_add, mul_mul_mul_comm, spaceChar, spaceChar]

/-- Adding `l` hyperbolic planes, that is, raising the rank by `2 * l`, keeps the splitting
character if `ν` is multiplied by `upsilonU1 ^ l`. Here `ν.spaceChar k` is the Hecke character
`x ↦ ν (x / x̄) * υ x ^ (-k)` of `E`, where `υ` is the splitting character of the Weil data.
`upsilonU1` is the restriction of `υ` to the norm-one ideles. -/
lemma spaceChar_add_two_mul : (ν * upsilonU1 ^ l).spaceChar (k + 2 * l) = ν.spaceChar k := by
  simp only [spaceChar, map_mul, map_pow, baseChange_upsilonU1]
  group

end AutChar

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.CentreCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n b m : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

/-- The homomorphism G_f → GL_n(∏_{w∈P} E_w) sending an element to its components at P. -/
noncomputable def _root_.GRHReadable.New.atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E]
    (P : Finset (FinPlace E)) : Gf E n →* GL n (LocProd P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.WeilAction
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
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

section

/-! ### The homomorphism to the group of Hom(S, T), and determinants -/

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] (p : G E s × G E s')
  (g : G E s)

attribute [local simp] _root_.GRHReadable.New.kronecker_mulVec_eq_matrixToVec
/-- For finite points `g`, `h`, the image of the pair `((1, g), (1, h))` under `onHom` has
infinite component `1`. -/
lemma G.onHom_fin (g : Gf E n) (h : Gf E n') :
    let k : G E (homSigns s s') := onHom ((1, g), 1, h)
    k = (1, k.2) := by
  simp [onHom_eq, mk_one_one, ← Pi.one_def]

end

end

/-! ### The Weil action of the pair and the theta kernel -/

end PairBasic

/-!
## The real Weil action of a pair and the kernel property

Real points `(x, y)` of a pair of unitary groups of signs `s`, `s'` act on the Fock space of
`Hom(S, T)`.

* `New.realPairWeil_polyVector`: block diagonal points (`New.blockDiagAlg`) act on the vector
  `New.Fock.polyVector _ P` of a polynomial `P` by a substitution and a character.
* `New.realPairWeil_vacVector`: they act on the vacuum by that character.
-/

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
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaLiftConvergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.G end GRHReadable.New.G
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

namespace New.ThetaKernel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.Matrix.Norms.L2Operator _root_.Prod
open _root_.NumberField (InfinitePlace)
open _root_.GRHReadable.New.DiscreteSeries (exists_conj_mem_dilationGroup)

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {V : Space E n' t} (Θ : ThetaKernel X S V)

/-- The operator norms ‖ω(k)‖ of a theta kernel on a Banach space are bounded for k in a compact
subset of the product of the two adelic groups (Banach–Steinhaus). -/
lemma exists_norm_le_of_isCompact {K : Set (G E s × G E t)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ k ∈ K, ‖Θ.ω k‖ ≤ C := by
  -- Each orbit map is continuous, hence bounded on `K`; then apply the Banach–Steinhaus theorem.
  have orbit_bdd (φ : X) : ∃ C : ℝ, ∀ k : K, ‖Θ.ω k φ‖ ≤ C := by
    simpa only [Subtype.forall] using
      hK.exists_bound_of_continuousOn (f := fun k ↦ Θ.ω k φ) (by fun_prop)
  simpa only [Subtype.forall] using banach_steinhaus orbit_bdd

/-- One step of reduction: for `g` an adelic point of the unitary group of `V`, there is an
archimedean point `y` with operator norm at most `2` at every infinite place such that the height of
`g (y,1)⁻¹` is at most half the height of `g`, or at most `2`. Height is 1/λ, where λ is the first
minimum, cut off at 1, of `V` moved by `g`. -/
theorem _root_.GRHReadable.New.Space.exists_height_mul_inv_le_max (V : Space E n' t) (g : G E t) :
    ∃ y : GInf E t, (∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2) ∧
      V.height (g * (y, 1)⁻¹) ≤ max (V.height g / 2) 2 := by
  -- The point `y` doubles the lattice vectors of length below `1` and at most halves the others.
  let W : Space E n' t := V.move g
  -- The lattice vectors of length below `1` are orthogonal to one another, so they span an
  -- isotropic space.
  let A (w : InfinitePlace E) : Matrix n' {ξ ∈ W.baseLattice | ‖W.archCoords ξ‖ < 1} ℂ :=
    fun i ξ ↦ W.archCoords ξ (w, i)
  have h_iso (w : InfinitePlace E) : (A w)ᴴ * (signMatrix t * A w) = 0 := by
    ext ⟨ξ, hξ, hξ_short⟩ ⟨η, hη, hη_short⟩
    refine (stdForm_dotProduct_fst (W.vecAtPoint ξ) (W.vecAtPoint η) w).symm.trans ?_
    rw [stdForm_vecAtPoint,
      form_eq_zero_of_norm_mul_lt_one hξ hη (by grw [hη_short.le, mul_one, hξ_short])]
    simp
  -- `y w` is within distance `1` of `1` and is a dilation along this space by the factor `2`.
  have h_dilation (w : InfinitePlace E) : ∃ z : USign t,
      dist (z : Matrix n' n' ℂ) 1 ≤ 1 ∧ ((z : GL n' ℂ) : Matrix n' n' ℂ) * A w = (2 : ℂ) • A w := by
    obtain ⟨z, hz_near, hz_dil, -⟩ := exists_conj_mem_dilationGroup (h_iso w) 1 one_pos
    exact ⟨z, hz_near, by simpa [one_add_one_eq_two] using hz_dil⟩
  choose y y_near y_dil using h_dilation
  have y_norm (w : InfinitePlace E) : ‖((y w : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
    grw [norm_le_norm_add_const_of_dist_le (y_near w), (IsStarProjection.one _).norm_le,
      one_add_one_eq_two]
  -- At `g y⁻¹` the lattice is no larger, and a vector has at least half its length at `g`, and
  -- twice it if that is below `1`.
  let W' : Space E n' t := V.move (g * (y⁻¹, 1))
  have h_half (ξ : n' → E) : (ξ ∈ W'.baseLattice → ξ ∈ W.baseLattice) ∧
      ‖W.archCoords ξ‖ ≤ 2 * ‖W'.archCoords ξ‖ := by
    -- The coordinates of `ξ` at `g` are those at `g y⁻¹` moved by `(y⁻¹, 1)`, which has norm at
    -- most `2` at every infinite place and is the identity at the finite places.
    have h_norm (w : InfinitePlace E) : ‖(adeleMatrix (y⁻¹, 1)).map fun a : 𝔸 E ↦ a.1 w‖ ≤ 2 :=
      (U.norm_inv _).trans_le (y_norm w)
    have h_crd : W.vecAtPoint ξ = (1 : ℕ) • adeleMatrix (y⁻¹, 1) *ᵥ W'.vecAtPoint ξ := by
      -- `-inv_mk`: with it simp expands inverses of pairs, such as `(y⁻¹, 1)⁻¹` into `(y, 1)`.
      simp [W, W', -inv_mk, vecAtPoint_move, adeleMatrix]
    simpa [ite_mem, Matrix.one_apply] using
      W.mem_and_norm_le_of_vecAtPoint ξ W' ξ (adeleMatrix (y⁻¹, 1)) 1 h_norm h_crd
  have h_double (ξ : n' → E) (hξ : ξ ∈ W.baseLattice) (hξ_short : ‖W.archCoords ξ‖ < 1) :
      W'.archCoords ξ = (2 : ℂ) • W.archCoords ξ := by
    have h_vec : W'.vecAtPoint ξ = adeleMatrix ((y, 1) : G E t) *ᵥ W.vecAtPoint ξ := by
      simp [W, W', vecAtPoint_move, adeleMatrix_mul]
    ext ⟨w, i⟩
    calc W'.archCoords ξ (w, i) = evalInf w ((adeleMatrix ((y, 1) : G E t) *ᵥ W.vecAtPoint ξ) i) :=
        congrArg (fun v : n' → 𝔸 E ↦ evalInf w (v i)) h_vec
      _ = (((y w : GL n' ℂ) : Matrix n' n' ℂ) * A w) i ⟨ξ, hξ, hξ_short⟩ :=
        (evalInf w).map_mulVec _ _ i
      _ = ((2 : ℂ) • W.archCoords ξ) (w, i) := by
        rw [y_dil]
        rfl
  have h_min : min (2 * W.firstMinimum) 2⁻¹ ≤ W'.firstMinimum := by
    refine le_firstMinimum_iff.mpr ⟨min_le_of_right_le (by norm_num), fun ξ hξ hξ_ne ↦ ?_⟩
    obtain ⟨h_lattice, h_le⟩ := h_half ξ
    by_cases hξ_short : ‖W.archCoords ξ‖ < 1
    · -- A short vector has twice its length at `g y⁻¹`.
      have h_norm_eq : ‖W'.archCoords ξ‖ = 2 * ‖W.archCoords ξ‖ := by
        simp [h_double ξ (h_lattice hξ) hξ_short, norm_smul]
      exact min_le_of_left_le (by linarith [firstMinimum_le (h_lattice hξ) hξ_ne])
    · -- A long vector keeps at least half its length.
      exact min_le_of_right_le (by linarith)
  refine ⟨y, y_norm, ?_⟩
  calc V.height (g * (y, 1)⁻¹) = W'.firstMinimum⁻¹ := by simp [height, W']
    _ ≤ (min (2 * W.firstMinimum) 2⁻¹)⁻¹ :=
      inv_anti₀ (lt_min (mul_pos two_pos firstMinimum_pos) (by norm_num)) h_min
    _ ≤ max (V.height g / 2) 2 := by
      rcases min_choice (2 * W.firstMinimum) 2⁻¹ with h_eq | h_eq <;>
        simp [h_eq, height, W, div_eq_mul_inv]

/-- Reduction theory with a height bound: there is a compact set `Ω` such that every `g` has a
rational `γ` and a real point `x` with `γ g x⁻¹ ∈ Ω` and operator norm at most the height of `g`
at every infinite place. Here `x` is the product of a list `l` of real points of norm at most `2`,
and `2 ^ l.length` is at most the height of `g`. -/
theorem _root_.GRHReadable.New.Space.exists_reduction_norm_le_height (V : Space E n' t) :
    ∃ Ω : Set (G E t), IsCompact Ω ∧ ∀ g : G E t, ∃ γ ∈ V.Γ, ∃ l : List (GInf E t),
      γ * g * (l.prod, 1)⁻¹ ∈ Ω ∧
      (∀ τ : InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ V.height g) ∧
      2 ^ l.length ≤ V.height g ∧
      ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
  -- Let `2 ^ k ≤ height g < 2 ^ (k + 1)`. After `k` halving steps the height is at most `2`, and
  -- Mahler's criterion applies.
  obtain ⟨Ω, hΩ, h_mahler⟩ := V.mahler_criterion 2
  -- By induction on `k`: `g` of height at most `2 ^ (k + 1)` is reduced by `k` steps.
  have h_reduce (k : ℕ) (g : G E t) (hg : V.height g ≤ 2 ^ (k + 1)) :
      ∃ γ ∈ V.Γ, ∃ l : List (GInf E t), l.length = k ∧ γ * g * (l.prod, 1)⁻¹ ∈ Ω ∧
        (∀ τ : InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 ^ k) ∧
        ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2 := by
    induction k generalizing g with
    | zero =>
      obtain ⟨γ, hγ, h_mem⟩ := h_mahler g (by simpa using hg)
      refine ⟨γ, hγ, [], rfl, by simpa [mul_def] using h_mem, fun τ ↦ ?_, by simp⟩
      simpa using (IsStarProjection.one _).norm_le
    | succ k ih =>
      -- One halving step by `y`, then the induction hypothesis at `g y⁻¹`.
      obtain ⟨y, hy_norm, hy_height⟩ := V.exists_height_mul_inv_le_max g
      have h_height : V.height (g * (y, 1)⁻¹) ≤ 2 ^ (k + 1) :=
        hy_height.trans (max_le (by linarith [pow_succ (2 : ℝ) (k + 1)])
          (le_self_pow₀ one_le_two k.succ_ne_zero))
      obtain ⟨γ, hγ, l, rfl, h_mem, hl_norm, hl_factors⟩ := ih _ h_height
      refine ⟨γ, hγ, l ++ [y], by simp, by simpa [mul_assoc] using h_mem, fun τ ↦ ?_, ?_⟩
      · simpa [pow_succ] using norm_mul_le_of_le (hl_norm τ) (hy_norm τ)
      · simpa [or_imp, forall_and] using ⟨hl_factors, hy_norm⟩
  refine ⟨Ω, hΩ, fun g ↦ ?_⟩
  obtain ⟨k, h_le, h_lt⟩ := exists_nat_pow_near (one_le_height g) one_lt_two
  obtain ⟨γ, hγ, l, rfl, h_mem, hl_norm, hl_factors⟩ := h_reduce k g h_lt.le
  exact ⟨γ, hγ, l, h_mem, fun τ ↦ (hl_norm τ).trans h_le, h_le, hl_factors⟩

/-- Fix `g₀` in the group of `S`. For every large exponent `a`, each `g` in the group of `V` has a
rational translate `γ g` such that the operator `ω (g₀, γ g)` has norm at most
`(2 * height g) ^ a`. -/
theorem eventually_exists_norm_omega_le_mul_height_pow (g₀ : G E s) :
    ∀ᶠ a : ℕ in Filter.atTop, ∀ g : G E t, ∃ γ ∈ V.Γ,
      ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * V.height g ^ a := by
  -- Write `γ g = z x` with `z` in a compact set and `x` a product of `k` real points of norm at
  -- most `2`, where `2 ^ k ≤ height g`. Each of the `k + 1` factors acts with norm at most `2 ^ a`.
  obtain ⟨Ω, hΩ, h_reduce⟩ := V.exists_reduction_norm_le_height
  -- The real points `(x, 1)` with `‖x_τ‖ ≤ 2` at every infinite place.
  let B : Set (G E t) := (Set.univ.pi fun _ : InfinitePlace E ↦
    {y : USign t | ‖((y : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2}) ×ˢ {1}
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_U_norm_le 2).prod isCompact_singleton
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ ({g₀, 1} : Set (G E s)) ×ˢ (Ω ∪ B), ‖Θ.ω x‖ ≤ C :=
    Θ.exists_norm_le_of_isCompact ((isCompact_singleton.insert g₀).prod (hΩ.union hB))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C] with a ha g
  -- Each factor acts with norm at most `2 ^ a`, by induction on the list.
  have h_prod {z : G E t} (hz : z ∈ Ω) (l : List (GInf E t))
      (hl : ∀ y ∈ l, ∀ τ : InfinitePlace E, ‖((y τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤ 2) :
      ‖Θ.ω (g₀, z * (l.prod, 1))‖ ≤ 2 ^ a * (2 ^ a) ^ l.length := by
    induction l using List.reverseRecOn with
    | nil => simpa [mul_def] using (hC (g₀, z) (by simp [hz])).trans ha
    | append_singleton l y ih =>
      have hy : ‖Θ.ω (1, y, 1)‖ ≤ 2 ^ a := (hC (1, y, 1) (by simp [B, hl y (by simp)])).trans ha
      calc ‖Θ.ω (g₀, z * ((l ++ [y]).prod, 1))‖
          = ‖Θ.ω (g₀, z * (l.prod, 1)) * Θ.ω (1, y, 1)‖ := by simp [mul_def, mul_assoc, ← map_mul]
        _ ≤ 2 ^ a * (2 ^ a) ^ l.length * 2 ^ a := by
            grw [norm_mul_le, ih fun x hx ↦ hl x (by simp [hx]), hy]
        _ = 2 ^ a * (2 ^ a) ^ (l ++ [y]).length := by simp [pow_succ, mul_assoc]
  obtain ⟨γ, hγ, l, h_mem, -, h_length, h_factors⟩ := h_reduce g
  have h_le : ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * (2 ^ a) ^ l.length := by
    simpa only [inv_mul_cancel_right] using h_prod h_mem l h_factors
  exact ⟨γ, hγ, by grw [h_le, pow_right_comm, h_length]⟩

end New.ThetaKernel

namespace New

/-! ## Convergence and adjointness of theta lifts of rapid functions -/

section Lift

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

/-- The theta lift from S with datum φ is the function h ↦ ∫_{Γ_S\G} θ(ω(g, h)φ) y(g) dg on the
group of T. -/
def Space.lift (φ : X) (y : G E s → ℂ) (h : G E t) : ℂ :=
  ∫ g : G E s, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure

namespace ThetaKernel

/-- Moderate growth of theta kernels: for a kernel (ω, θ) for S, T there are C and A with
|θ(ω(g, h)φ)| ≤ C‖φ‖(ht(g) ht(h))^A for all g, h and all data φ. -/
lemma moderate_growth :
    ∃ (C : ℝ) (A : ℕ), ∀ (g : G E s) (h : G E t) (φ : X),
      ‖K.θ (K.ω (g, h) φ)‖ ≤ C * ‖φ‖ * (S.height g * T.height h) ^ A := by
  -- Reduce each variable separately, with one exponent `A` for both: the kernel does not change
  -- under left multiplication by a rational pair `(γ, δ)`, and `K.ω (γ * g, δ * h)` is the product
  -- of `K.ω (γ * g, 1)` and `K.ω (1, δ * h)`, each bounded by
  -- `eventually_exists_norm_omega_le_mul_height_pow`.
  obtain ⟨A, h_left, h_right⟩ : ∃ A : ℕ,
      (∀ g : G E s, ∃ γ ∈ S.Γ, ‖K.swap.ω (1, γ * g)‖ ≤ 2 ^ A * S.height g ^ A) ∧
      ∀ h : G E t, ∃ δ ∈ T.Γ, ‖K.ω (1, δ * h)‖ ≤ 2 ^ A * T.height h ^ A :=
    ((K.swap.eventually_exists_norm_omega_le_mul_height_pow 1).and
      (K.eventually_exists_norm_omega_le_mul_height_pow 1)).exists
  refine ⟨‖K.θ‖ * 2 ^ A * 2 ^ A, A, fun g h φ ↦ ?_⟩
  obtain ⟨γ, hγ, hγ_le⟩ := h_left g
  obtain ⟨δ, hδ, hδ_le⟩ := h_right h
  calc _ = ‖K.θ ((K.swap.ω (1, γ * g) * K.ω (1, δ * h)) φ)‖ := by
        simp [K.rat_mul hγ hδ, rep_apply_apply]
    _ ≤ ‖K.θ‖ * (2 ^ A * S.height g ^ A * (2 ^ A * T.height h ^ A) * ‖φ‖) := by
        grw [K.θ.le_opNorm, ContinuousLinearMap.le_opNorm, norm_mul_le_of_le hγ_le hδ_le]
    _ = _ := by ring

/-- For fixed `h` and `φ`, the kernel `g ↦ θ (ω (g, h) φ)` has moderate growth on the group of
`S`: it is at most a constant times a power of the height. -/
lemma isModerate (φ : X) (h : G E t) : S.IsModerate fun g : G E s ↦ K.θ (K.ω (g, h) φ) := by
  obtain ⟨C, A, h_growth⟩ := K.swap.moderate_growth
  exact ⟨C * ‖φ‖ * T.height h ^ A, A, fun g ↦ by simpa [mul_pow, ← mul_assoc] using h_growth h g φ⟩

/-- For `y` automorphic of rapid decay for `S`, the integrand `g ↦ θ (ω (g, h) φ) y (g)` of the
lift is integrable on `S.Γ \ G`. -/
lemma integrable_theta_mul (hy : y ∈ S.rapidFunctions) (φ : X) (h : G E t) :
    Integrable (fun g : G E s ↦ K.θ (K.ω (g, h) φ) * y g) S.quotMeasure := by
  obtain ⟨hy_aut, hy_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  exact (hy_rapid.mul (K.isModerate φ h)).integrable (.mul (by fun_prop) hy_aut.continuous)

variable (hr : y ∈ S.rapidFunctions) in
include hr in
/-- The theta lift (φ, y) ↦ `New.Space.lift` K φ y as a ℂ-bilinear map from X and rapidly
decaying automorphic functions for S to functions on the group of T. The definition also takes an
argument `hr : y ∈ S.rapidFunctions` for a function `y` that the map does not use. -/
def liftBilin : X →ₗ[ℂ] S.rapidFunctions.1 →ₗ[ℂ] G E t → ℂ :=
  LinearMap.mk₂ ℂ (fun φ y ↦ lift K φ y)
    (by simp [add_mul, funext_iff, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, lift, ← integral_const_mul, ← mul_assoc])
    (by simp [funext_iff, mul_add, integral_add, integrable_theta_mul, lift])
    (by simp [funext_iff, mul_left_comm, lift, ← integral_const_mul])

end ThetaKernel

end Lift

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelLaws
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

omit [WeilData E] in
@[simp]
lemma Modulus.factor_reductionGL {𝔪 𝔫 : Modulus E} {h : 𝔫.ideal ≤ 𝔪.ideal} {k : stdLevel E n} :
    (reductionGL 𝔫 k).val.map (factor h) = (reductionGL 𝔪 k).val :=
  Matrix.ext fun i j ↦ by simp [reductionGL]

/-! ### Bilinearity, twisting, integral translations and seesaw identities -/

/-- The value θ^{S,T}_{a,b}[Ψ, P](g, h) of the theta kernel as a complex bilinear form in the
function Ψ modulo 𝔪 and the polynomial P. -/
def modKernelBilin (g : G E s) (h : G E s') :
    (Matrix n' n 𝔪.ResidueRing → ℂ) →ₗ[ℂ] MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun Ψ P ↦ modKernel S T a b 𝔪 Ψ P g h)
    (fun Ψ Ψ' P ↦ by simp [modKernel, pairTheta, modDatum, Pi.add_comp])
    (fun c Ψ P ↦ by simp [modKernel, pairTheta, modDatum, Pi.smul_comp])
    (fun Ψ P P' ↦ by simp [modKernel, pairTheta, modDatum])
    (fun c Ψ P ↦ by simp [modKernel, pairTheta, modDatum])

@[simp]
lemma modKernelBilin_apply (g : G E s) (h : G E s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    modKernelBilin S T a b 𝔪 g h Ψ P = modKernel S T a b 𝔪 Ψ P g h :=
  rfl

/-! ### Negation -/

/-! ### Passing to a smaller ideal -/

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

end New

end KernelLaws

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.TameModulus
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.IsIntMatrix end GRHReadable.New.IsIntMatrix
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters on determinants, local values and characters tame for a modulus

This file evaluates characters of U(1)(𝔸), the norm-one ideles of the CM field E, on determinants of
elements of K₀ = `New.stdLevel E n`. Here `New.stdLevel E n` is the stabiliser of the standard
lattice in the finite adelic unitary group `New.Gf E n`. A character of weight `e` and residue
characters `ψ` (`New.AutChar.HasWeight`) takes at `det k`, for `k` in K₀, the product of the `ψ w`
at the determinants of the reductions of `k`. Local values are read through `New.atPlaces P`, the
map to the components at the places of a finite set `P`, and through `New.Exchange.localChar P ξ k`,
the character `ξ |·| ^ (k / 2)` of the product of the completions at `P`. For a modulus 𝔪
(`New.Modulus`, an ideal of O_E prime to its conjugate), the reduction K₀ → GL_n(O_E/𝔪) is onto, and
a character tame for 𝔪 is given on determinants of K₀ by a character of O_E/𝔪.

## Main definitions and results

* `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel`,
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel`: on determinants of `stdLevel E n`, a tame
  character is its local character at the ramified places, and `New.WeilData.upsilonU1` is trivial.
* `New.Rows.exists_reductionGL_eq`, `New.Rows.liftMod`: reduction `New.Modulus.reductionGL` :
  K₀ → GL_n(O_E/𝔪) is onto, with lifts supported at the places dividing 𝔪 and their conjugates.
* `New.Modulus.charOfTamePart`: the character of O_E/𝔪 with given components at the residue fields.
* `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.apply_det`: ν is tame for 𝔪 with character χ;
  then ν(det k) = χ(det(k mod 𝔪)) for k in K₀.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1; K₀ = G_f ∩
  GL_n(Ô) is the stabiliser of the standard lattice.
* `New.G.det`: The determinant, from the adelic unitary group of signs s (pairs of an archimedean
  and a finite part) to the adeles x of E with x x̄ = 1.
* `New.Exchange.SplitTameChar.semilocalChar`: The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an
  idele supported on S, extended by 0 to non-invertible elements.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-! ## Characters of given weight on determinants of integral unitary points -/

namespace New.AutChar.HasWeight

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.GRHReadable.New.IsIntMatrix

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {s : n → ℤˣ}

/-- Let `μ` have weight `e` and tame part `ψ` (`μ.HasWeight e ψ`, with `ψ u` a character of the
residue field at `u`), and let `ψ` be trivial outside the distinct places `w i`. Then for `k` in the
stabiliser `K₀ = stdLevel E n` of the standard lattice, `μ (det k) = ∏ i, ψ (w i) (det (k mod w
i))`, where `detFin s k` is the determinant of `k` as a norm-one adele. -/
lemma apply_det_eq_prod (h : μ.HasWeight e ψ) {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
    (hw : w.Injective) (hψ : ∀ u : FinPlace E, u ∉ Set.range w → ψ u = 1) (k : stdLevel E n) :
    μ.val (detFin s k.val) = ∏ i : ι, ψ (w i) (stdLevel.reduceAt (w i) k).val.det := by
  -- Reduction modulo a place is a ring homomorphism on `Ô E`, so it commutes with `det`.
  have h_red (u : FinPlace E) (h_int : (G.adeleMatrix (s := s) (1, k.val)).det.snd ∈ Ô E) :
      reduceAt u ⟨_, h_int⟩ = (stdLevel.reduceAt u k).val.det := by
    -- `convert!` matches `RingHom.map_det` across the coercions between `Ô E`, `𝔸f E` and the
    -- finite part of `(1, k)`; the remaining goal is the finite part of the determinant.
    convert! RingHom.map_det ..
    -- `simp` reduces both sides to the entries of `k`; they agree up to the coercion into `Ô E`.
    simp [det_apply', snd_sum, snd_prod]
    rfl
  -- `μ (det k)` is the archimedean part, which is `1`, times the tame product, which is a product
  -- over the places `w i` because `ψ` is trivial elsewhere.
  have hψ_map : ∀ u : FinPlace E, u ∉ Finset.univ.map ⟨w, hw⟩ → ψ u = 1 := by simpa using hψ
  have h_int : (detFin s k.val : 𝔸 E).snd ∈ Ô E := by simp [det_mem (mem_stdLevel.mp k.property)]
  rw [h.apply_eq _ h_int, finprod_tame_eq_prod_reduceU1 (u := detFin s k.val) hψ_map h_int]
  simp [reduceU1, h_red]

/-- A character `μ` with trivial tame part (`μ.HasWeight e 1`) is trivial on the determinant
`detFin s k` of every `k` in the stabiliser `stdLevel E n` of the standard lattice. -/
lemma apply_det_eq_one (h : μ.HasWeight e 1) {k : Gf E n} (hk : k ∈ stdLevel E n) :
    μ.val (detFin s k) = 1 := by
  -- The archimedean part of `det (1, k)` is `1`, and the tame part is trivial at every place.
  ext
  -- `↓` turns the tame product into a product over `∅` before simp unfolds it; without it
  -- `∏ᶠ w, 1 (reduceAt w (det k))` is left.
  simp [h.apply_eq, det_mem (mem_stdLevel.mp hk), ↓finprod_tame_eq_prod_reduceU1 (S := ∅)]

end New.AutChar.HasWeight

/-!
## Values of the local characters at determinants

* `New.Exchange.spaceChar_rankTwist`: in even rank the two twists by the splitting character cancel.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Gf _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {P : Finset (FinPlace E)} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}

/-- Given Weil data on E, `upsilonU1` is the restriction of its splitting character υ to the
norm-one ideles, a character of U(1)(𝔸) trivial on E, with trivial tame part. It is trivial on
`detFin s k`, the determinant of (1, k) in G, for every `k` in the stabiliser `stdLevel E n` of the
standard lattice Ô^n. -/
@[simp]
lemma upsilonU1_detFin_eq_one_of_mem_stdLevel [WeilData E] (hk : k ∈ stdLevel E n) :
    upsilonU1.val (detFin s k) = 1 :=
  upsilonU1_hasWeight.apply_det_eq_one hk

/-- The local character `localChar P ξ k` at the determinant of the components of `g` at `P` is
`ξ t * |t| ^ (k / 2)`, for the idele `t = detOn P g.val` that is `det g` at `P` and `1`
elsewhere. -/
@[simp]
lemma localChar_det (ξ : HeckeChar E) (k : ℤ) (g : Gf E n) :
    localChar P ξ k (atPlaces P g).val.det =
      ξ.val (detOn P g.val) * √(ideleAbs (detOn P g.val)) ^ k := by
  -- Both sides are products over the places `w` of `P` of `ξ (t w) * √‖t w‖ ^ k`, where `t w` is
  -- the idele with the component of the determinant of `g` at `w` and `1` elsewhere.
  let t (w : P) : (𝔸 E)ˣ := locFullIdele w.val (GeneralLinearGroup.det (atPlace w.val g))
  -- The inclusion of the circle into `ℂ` is multiplicative.
  have h_coe (s : Finset P) (f : P → Circle) : ((∏ w ∈ s, f w : Circle) : ℂ) = ∏ w ∈ s, (f w : ℂ) :=
    map_prod Circle.coeHom f s
  calc localChar P ξ k (atPlaces P g).val.det
    _ = ∏ w : P, (ξ.val (t w) * √(ideleAbs (t w)) ^ k : ℂ) := by
      rw [← GeneralLinearGroup.val_det_apply, localChar, MulChar.ofUnitHom_coe]
      simp [t, g.val.map_det, atPlaces, atPlace, ideleAbs_locFullIdele, prod_mul_distrib]
      -- The values of `ξ` agree factor by factor, by the definitions of `finPart` and
      -- `locFullIdele`.
      exact .inl rfl
    _ = ξ.val (∏ w, t w) * √(ideleAbs (∏ w, t w)) ^ k := by
      simp [t, h_coe, Real.sqrt_prod, ideleAbs_locFullIdele, prod_zpow, prod_mul_distrib]
    _ = _ := by rw [detOn_eq_prod, ← P.prod_coe_sort]

end New.Exchange

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulChar _root_.NumberField _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Rows _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Modulus _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.AutChar _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- Let `𝔪` be a modulus of the CM field `E`, that is, a nonzero ideal of O_E that no prime divides
together with its conjugate. Then every `g` in GL_n(O_E/𝔪) is the reduction modulo `𝔪` of some `k`
in K₀ = `stdLevel E n`, the stabiliser of Ô^n in the finite adelic unitary group `Gf`. Moreover `k`
can be chosen supported on the places dividing `𝔪` and their conjugates, meaning its component is 1
at every other place. -/
lemma Rows.exists_reductionGL_eq :
    ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n 𝔪.places ∧ 𝔪.reductionGL k = g := by
  -- Lift the entries of `g` to `Ô`. At each place dividing `𝔪` the component of the lift is
  -- invertible over the local integers; `ofSplitPlaces` glues these components to a unitary
  -- element.
  have h_lift (i j : n) : ∃ m : Ô E, 𝔪.reduction m = g i j := 𝔪.reduction_surjective (g i j)
  choose M hM using h_lift
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinPlace E), ↑S = 𝔪.places := 𝔪.places.toFinite.exists_finset_coe
  have h_split (w : FinPlace E) (hw : w ∈ S) : star w ∉ S :=
    fun hw' ↦ 𝔪.isConjDisjoint_places.le_compl_right (hS.le hw) (hS.le hw')
  let Mloc (w : S) : Matrix n n (LocInt w.val) :=
    fun i j ↦ ⟨(M i j).val w, mem_Ô.mp (M i j).property w⟩
  -- The residue of `Mloc w` is the invertible matrix `g` read modulo `w`.
  have h_unit (w : S) : IsUnit (Mloc w) := by
    refine isUnit_of_mapMatrix (IsLocalRing.residue _)
      ⟨g.map (modulusResidue 𝔪 (hS.le w.property)), ?_⟩
    -- Both sides are the residue at `w` of the entry `M i j`.
    have h_res (i j : n) :
        reduceAt w.val (M i j) = IsLocalRing.residue (LocInt w.val) (Mloc w i j) := rfl
    ext i j
    simp [← hM, h_res]
  let γ (w : S) : GL n (LocField w.val) := .map (LocInt w.val).subtype (h_unit w).unit
  -- `ofSplitPlaces` glues the local components `γ w`, which are integral, into an element of `K₀`.
  have h_int : ofSplitPlaces h_split γ ∈ stdLevel E n :=
    (ofSplitPlaces_mem_stdLevel h_split γ).mpr fun w ↦ ⟨(h_unit w).unit, rfl⟩
  refine ⟨⟨ofSplitPlaces h_split γ, h_int⟩, ?_, ?_⟩
  · simpa only [← hS] using ofSplitPlaces_mem_supportedOn h_split γ
  -- Reduction modulo `𝔪` only sees the components at `𝔪.places`, where the entries agree with `M`.
  have h_comp (i j : n) (w : FinPlace E) (hw : w ∈ 𝔪.places) :
      (ofSplitPlaces h_split γ).val.val i j w = (M i j).val w := by
    have h_at : (ofSplitPlaces h_split γ).atPlace w = γ ⟨w, hS.ge hw⟩ :=
      atPlace_ofSplitPlaces h_split γ ⟨w, hS.ge hw⟩
    exact congrArg (fun A : GL n (LocField w) ↦ A i j) h_at
  ext i j
  rw [← hM]
  exact reduction_congr 𝔪 (h_comp i j)

/-- A chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places dividing 𝔪 and their
conjugates. -/
def Rows.liftMod : stdLevel E n := (exists_reductionGL_eq g).choose

@[simp]
lemma Rows.reductionGL_liftMod : 𝔪.reductionGL (liftMod g) = g :=
  (exists_reductionGL_eq g).choose_spec.right

@[simp]
lemma Rows.reductionGL_surjective : Surjective (𝔪.reductionGL (n := n)) :=
  fun g ↦ ⟨liftMod g, reductionGL_liftMod g⟩

/-! ### Tame characters -/

/-- The multiplicative character x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪, for characters ψ_w of the
residue fields. -/
@[simps -isSimp]
def Modulus.charOfTamePart (𝔪 : Modulus E) (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    MulChar 𝔪.ResidueRing ℂ :=
  MulChar.mk
    { toFun x := ∏ᶠ w : places 𝔪, ψ w (modulusResidue 𝔪 w.2 x)
      map_one' := by simp
      map_mul' := by simp [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib] }
    (by
      -- a non-unit lies in a maximal ideal `M`; the factor at the place under `M` vanishes
      rintro ⟨x⟩ hx
      obtain ⟨M, hM_max, hM⟩ := exists_max_ideal_of_mem_nonunits hx
      let w : places 𝔪 := ⟨⟨M.under _, inferInstance, NeZero.out⟩, le_comap_of_map_le (by simp)⟩
      refine finprod_eq_zero _ w ?_ (toFinite _)
      -- The residue of `x` at `w` is `0`, as `x` lies in the maximal ideal `M` over `w`.
      show ψ w.val (algebraMap (𝓞 E) (ResField w.val) x) = 0
      rw [algebraMap_ResField_eq_zero.mpr hM, MulChar.map_zero])

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {𝔪 : Modulus E} {a : 𝓞 E}
  {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ} {s : n → ℤˣ}

/-- Let `ν` be a character of `[U(1)]`, that is, an `AutChar E`, a character of U(1)(𝔸) trivial on
elements coming from E, that has weight `e` and tame part `ψ` (`HasWeight`), where `ψ` is a family
of residue-field characters ψ_w that are trivial for every finite place w not dividing the modulus
`𝔪`. Then for `k` in K₀ = `stdLevel E n`, the value of `ν` at the norm-one adele `detFin s k` is
`𝔪.charOfTamePart ψ` at the determinant of `k` mod `𝔪`. Here `𝔪.charOfTamePart ψ` is the character
x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪. -/
lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hν : HasWeight ν e ψ) (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (k : stdLevel E n) :
    ν.val (detFin s k.val) = 𝔪.charOfTamePart ψ (𝔪.reductionGL k).val.det := by
  -- `apply_det_eq_prod`: `ν (det k)` is the product over `w ∣ 𝔪` of `ψ w (det (k mod w))`.
  rw [hν.apply_det_eq_prod (ι := 𝔪.places) Subtype.val_injective (by simpa using hψ)]
  simp [charOfTamePart, Matrix.det_apply, stdLevel.reduceAt, finprod_eq_prod_of_fintype,
    reductionGL]

end New

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CongruenceLevelMatching
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matching unit pairs at congruence levels and at unramified places of a step

This file concerns base change along a step `E' / E` (`New.IsStep`): an extension of prime degree
with a character `μ` of the finite ideles of `E`. It constructs levels at which the unit functions
match in the sense of `New.IsMatchingPair`.

## Main definitions and results

* `New.cocyclesSplit_and_isMatchingPair_of_congruence`: at a principal congruence level over a
  profinite ring with tame action, the cocycles split and the indicator functions of the level form
  a matching pair.
* `New.IsStepUnramifiedAt`: `w` is unramified in `E'`, and `μ ∘ Nm` kills the local units above `w`.
* `New.exists_isTameAtLevel_intAdeleMap`: `σ ≠ 1` is tame (`New.IsTameAtLevel`) on the integral
  adeles of `E'` at every `σ`-fixed level that vanishes at the totally ramified places dividing a
  fixed integer `C`.
* `New.exists_isBaseChangeLevel`: below any open subgroup `H` over `E` there are local levels over
  `E'` whose groups above any set of places are `σ`-stable, have split cocycles, and carry matching
  indicator functions.

Notions from other files:
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `τ` with `τ ^ p = 1` and a level `m`
  under which descent works.
* `New.CocyclesSplit`: every `s` in `K` of twisted norm `1` under `τ` is a coboundary `t * (τ t)⁻¹`
  on the support of `u`, for some `t ∈ K` that is `1` off it.
* `New.IsMatchingPair`: a function `f` and a twisted function `φ` match, one characteristic
  polynomial at a time, through a polynomial root (`New.IsNormRoot`).
* `New.localLevel`: the elements of `New.Gf E n` whose component at each place of a set `S` lies in
  a given local group, by default `GL_n` of the local integers, with no condition outside `S`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## Matching pairs at a congruence level over a profinite ring

The main lemma, `New.cocyclesSplit_and_isMatchingPair_of_congruence`, is the local input to the
comparison of trace formulas in base change at places with a principal congruence level.
-/

/-!
## Unramified places of a step and levels with matching unit pairs

`New.placesAbove E' S` is the set of places above `S` and its conjugates, `New.idem A` the adele
that is `1` at the places of `A` and `0` elsewhere, `New.kerCompNorm E' μ` the kernel of `μ ∘ Nm`,
`New.baseChangeGf` the inclusion of the unitary groups, `New.galoisGf σ` the Galois action, and
`New.IsMatchingPairAbove` the matching condition `New.IsMatchingPair` above `S`.
-/

section BaseChangeLevel

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Subtype _root_.Set.Subtype

namespace New

variable {E E' n : Type}
  [Field E]
  [CMType E]
  [Field E']
  [CMType E']
  [Algebra E E']
  [Fintype n]
  [DecidableEq n]
  {σ : Gal(E'/E)}
  (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ}
  {f : E →+* E}

/-- The finite adele that is `1` at the places of `A` and `x` at the others. -/
noncomputable def adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F))
    (x : 𝔸f F) : 𝔸f F :=
  x + idem A * (1 - x)

/-- The adele `adeleOneOn A x`, which is `1` on `A` and `x` off `A`, is continuous in `x`. -/
@[fun_prop]
lemma continuous_adeleOneOn {F : Type} [Field F] [NumberField F] (A : Set (FinPlace F)) :
    Continuous (adeleOneOn A) := by
  unfold adeleOneOn
  fun_prop

/-- The ring homomorphism from the integral finite adeles of `E` to those of `F` induced by an
embedding `f : E → F`. -/
noncomputable def intAdeleMap {F : Type} [Field F] [NumberField F] (f : E →+* F) : Ô E →+* Ô F :=
  (adeleMap f).restrict (Ô E) (Ô F) fun _ ↦ (adeleMap_mem_Ô f).mpr

/-- For a ring endomorphism `f` of `E`, the `i`-th iterate of `intAdeleMap f` is the restriction of
`adeleMap f ^ i` to the integral adeles. -/
@[simp] lemma intAdeleMap_iterate (i : ℕ) (x : Ô E) :
    ((intAdeleMap f)^[i] x : 𝔸f E) = (adeleMap f ^ i) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (intAdeleMap f x)

end New

end BaseChangeLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change in prime degree for definite U(n): a weak base change eigenform

Base change of algebraic modular forms on the definite unitary group along a step E'/E of prime
degree (`New.IsStep`), from the twisted trace identity `New.twisted_trace_identity`.

* `New.IsWeakBaseChange`: f' is a weak base change of f off a finite set of places.
* `New.IsLocalMatching`: matching test functions over E and E' above a finite set Z of places.
* `New.exists_isWeakBaseChange_of_matching`: an eigenform over E' that is a weak base change of f
  and has prescribed eigenvalues for the local operators.

Notions from other files that the statements use:
* `New.IsStep E' μ`: `E` contains a primitive 5040th root of unity, `E'` is a CM field, Galois of
  prime degree over `E`, with an integer of trace `1`, and `μ` is a character of the finite ideles
  of `E` with open kernel, trivial on `E^×`, such that `μ (z z̄) = 1` exactly when `z` is an element
  of `E^×` times the norm of a finite idele of `E'`.
* `Z.conjClosure` is `Z ∪ Z̄`, and `New.placesAbove E' Z` is the set of places of `E'` above it.
* `New.sphericalAt π w`: the vectors fixed by the integral elements supported at `w` and `w̄`.
  `New.HasHeckePolyAt f w hw P`: `f` is spherical at `w` and an eigenvector of each `New.heckeSplit`
  there, and `P` is built from the eigenvalues and the norm of `w`.
* `New.IsMatchingPairAbove σ μ Z K f φ`: `(f, φ)` is a matching pair of test functions for the
  twisted trace identity at the places above `Z`, at level `K`.
* `New.heckeFun ρ L F` is the Hecke operator `∑_{g ∈ G/L} F g • ρ g`, `New.levelSpace ρ L` is the
  `L`-fixed space, and `New.Weight.baseChange` is the weight pulled back to `E'`.

## Relation to the literature

Known result: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). Here the lift goes from U(n) over E to U(n) over E' rather than to GL_n, with E'/E tame
and E containing enough roots of unity, and only existence is proved. Hecke polynomials match where
the place splits completely and an auxiliary character is trivial, tame types are kept, and class
sums are compared directly, without stabilisation. Source: J.-P. Labesse, Changement de base CM et
séries discrètes, in On the stabilization of the trace formula, 2011, Cor. 5.3, and Cohomologie,
stabilisation et changement de base, Astérisque 257, 1999; J. Arthur and L. Clozel, Simple algebras,
base change, and the advanced theory of the trace formula, Ann. Math. Studies 120, 1989; local
matching after P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Prop. 2.1 (norms inverted inside O[γ]) and J.-P. Labesse, Fonctions élémentaires et lemme
fondamental pour le changement de base stable, Duke Math. J. 61, 1990.
-/

namespace New

open _root_.NumberField _root_.Filter _root_.Module _root_.Module.End _root_.GRHReadable.New.Gf _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E']
  [Fintype n] [DecidableEq n]

variable {μ : (𝔸f E)ˣ →* ℂˣ}

section LocalOperators

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

/-- The `L`-fixed vectors that are generalised eigenvectors of the Hecke operator of `F i` for
the eigenvalue `θ i`, for every `i`. -/
noncomputable def heckeGenEigenspace (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) :
    Submodule ℂ M :=
  levelSpace ρ L ⊓ ⨅ i : ι, (heckeFun ρ L (F i)).maxGenEigenspace (θ i)

@[simp]
lemma mem_heckeGenEigenspace {ρ : Representation ℂ G M} {L : Subgroup G} {F : ι → G → ℂ}
    {θ : ι → ℂ} {x : M} :
    x ∈ heckeGenEigenspace ρ L F θ ↔
      x ∈ levelSpace ρ L ∧ ∀ i : ι, x ∈ (heckeFun ρ L (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeGenEigenspace, Submodule.mem_inf, Submodule.mem_iInf]

end LocalOperators

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.WeightCongruence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℓ-adic models of algebraic forms and congruences that change the weight

A prime `l` and an isomorphism `ιℓ` from `ℂ` to the algebraic closure of `ℚ_[l]` are fixed. Twisting
an algebraic modular form by its weight, evaluated at the components of `g` above `l`, gives its
`l`-adic model. An ultrametric Stone–Weierstrass theorem is proved. It shows that combinations of
matrix coefficients of free weights are uniformly dense among continuous `l`-adic functions that
factor through general linear groups over one finite extension of `ℚ_[l]`.

## Main definitions and results

* `New.padicComponents`: the continuous homomorphism sending `g` to its components at the places
  above `l` induced by the embeddings `New.weightEmbedding`, one for each infinite place.
* `New.padicModel`: the `ιℓ`-semilinear map `f ↦ (g ↦ M ρ_κ'(z g)⁻¹ ιℓ(f g))`, where `ρ` is
  `New.weylRep` and `z` is `New.padicComponents`.
* `New.stoneWeierstrass_ultrametric`: a function that agrees with an element of `N` on each fibre of
  the family of all multipliers lies in the closure of `N`.
* `New.mem_uniformClosure_weylRep_coeff`: a continuous function that factors through
  `z : X → ∏ GL_N(k)`, whose entries lie in one finite extension of `ℚ_[l]`, is a uniform limit
  (`New.uniformClosure`) of combinations of matrix coefficients of free weights.
* `New.GaloisRep.exists_padicModel_hecke_contraction`: a Hecke operator at a split place, acting on
  `l`-adic functions without increasing the sup norm. It acts on the model of an eigenform by a
  fixed multiple of a coefficient of the Hecke polynomial.
* `New.padicModel_mem_uniformClosure`: the model of a form `f` is a uniform limit from the span of
  models of forms of level `K` and character `θ` whose weights are free (`New.HasNoSmallRelations`)
  at a chosen set `T` of places, if the elements of `K` trivial over `T` fix `f` and have `θ = 1`.

Notions from other files:
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Weight`: for `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ; its rows and columns are indexed by
  `WeylIndex`/`WeylIndexFamily`, the coordinates of vectors of weight κ.
* `New.HasHeckePolyAt`: At the split place w, f is fixed by K_w, each Hecke operator T_{w,j} acts on
  f by a scalar t_j, and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.

## Relation to the literature

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The result
concerns scalar-valued functions on a compact space over an ultrametric normed field. A continuous
function that agrees with some member of a subspace on each level set of the subspace's multipliers
lies in the closure of that subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass theorem in
fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued Functions
(1977) and Topics in Functional Analysis over Valued Division Rings (1982).

Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. No completed cohomology or congruences modulo powers of l are used. Source: M. Emerton, V.
Paškūnas, On the density of supercuspidal points of fixed regular weight, J. Éc. polytech. Math. 7
(2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and supercuspidal
representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).
-/

noncomputable section

/-!
## The ℓ-adic model of an algebraic form

* `New.comp_weightRep_eq_weylRep_mulVec`: on a rational point the weight acts, after `ιℓ`, through
  `New.padicComponents`.
-/

section EllAdicModel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.RingHomClass _root_.IntermediateField

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {l : ℕ} [Fact l.Prime] [PadicIso l] (κ κ' : Weight E)

/-- The homomorphism sending g to the family, over infinite places v, of its component at the place
induced by x ↦ ιΦ_v(x̄) (`New.weightEmbedding`; Φ_v is the embedding of the CM type at v, x̄ the
complex conjugate of x), read in GL_n(Q̄_l). -/
@[simps! -isSimp toFun]
def padicComponents : Gf E n →ₜ* NumberField.InfinitePlace E → GL n (PadicAlgCl l) where
  toMonoidHom := MonoidHom.pi fun v ↦
    (GeneralLinearGroup.map
        (exists_placeOfEmb_extension (weightEmbedding (toRingHom ιℓ) v)).choose).comp
      (Gf.atPlace (placeOfEmb (weightEmbedding (toRingHom ιℓ) v)))
  continuous_toFun := continuous_pi fun v ↦ (continuous_adeleExtension
    (weightEmbedding (toRingHom ιℓ) v)).generalLinearGroup_map.continuousOn.domRestrict

end New

end EllAdicModel

/-!
## Density of matrix coefficients of weights

A Stone–Weierstrass theorem over an ultrametric field `k`, applied to matrix coefficients of general
linear groups. For a submodule `N` of `C(X, k)`, `N / N` is the set of its multipliers.
-/

/-! ## Approximation by forms with weights free at chosen places -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LevelModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `New.modDatum` of indicator functions of classes. Finally it proves a lemma
of algebra: if ∏ (T - a i) = 0 with all a i ≠ 0 and ∏ (S T^k - α i a i^k) = 0 for every k > 0, then
∏ (S - α i) = 0.

## Main definitions and results

* `New.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `New.isSchwartzBruhat_residueDatum`: the function `New.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`New.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `New.Rows.liftFn_eq_residueDatum`, `New.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `New.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `New.exists_rho_finVec_vacElem_eq_sum_modDatum`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `New.modDatum` of the indicator
  functions of classes modulo `𝔪`, with values of `New.stdLattice.selfDualAddChar` as coefficients.
* `New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow`: the lemma of algebra just stated, for S and T in a
  ring that commute with the image of a ring homomorphism from a field K.

Notions from other files:
* `New.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`New.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

/-! ## Residue data and translates of the vacuum -/

section ResidueDataApi

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.Valued _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.NumberField

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E}

/-- For a place `w` dividing the modulus `𝔪` and an element `k` of the integral finite adelic
unitary group `stdLevel E n`, reducing `k` modulo `𝔪` (`reductionGL`) and then modulo `w`
(`modulusResidue`) is the reduction `stdLevel.reduceAt w k` of `k` at `w`. -/
@[simp]
lemma Rows.reductionGL_map_modulusResidue (𝔪 : Modulus E) {w : FinPlace E} (h : w ∈ 𝔪.places)
    (k : stdLevel E n) :
    (reductionGL 𝔪 k).val.map (modulusResidue 𝔪 h) = (stdLevel.reduceAt w k).val := by
  ext i j
  exact modulusResidue_reduction 𝔪 h _

open _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

end

open _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E} [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : Space E n s) (V' : Space E n' s')

/-- The datum `New.modDatum` of a function `Ψ` on matrices modulo `𝔪` with the Gaussian
`Fock.vacVector` as real part is what the operator `schrodingerOp` of the lift of `Ψ` (`vecToMatrix`
reads vectors as matrices) makes of the vacuum `vacElem` of `V.hom V' = Hom(V, V')`. Here
`V : Space E n s` and `V' : Space E n' s'` have signs `s`, `s'` (units ±1), and `E` carries a CM
type (`CMType E`) and Weil data (`WeilData E`). For a function `Φ` on finite adelic vectors,
`New.Space.schrodingerOp W P Φ` is the operator on `𝒮 W` (the space on which `W.ϱ` acts, which
contains the vacuum `vacElem`) that realizes `Φ` at the places `P`: the combination of Heisenberg
translations whose counterpart in the Schrödinger model at `P` carries the indicator of the integral
vectors to `Φ`, if there is one. -/
@[simp↓]
lemma modDatum_vacVector (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    modDatum V V' 𝔪 Ψ Fock.vacVector =
      schrodingerOp (V.hom V') 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix))
        (Space.vacElem (V.hom V')) := by
  -- The operator of the real part commutes with `schrodingerOp` and, for the Gaussian, fixes the
  -- vacuum.
  simp [modDatum, integrated_schrodingerOp]

end ResidueDataApi

end New

/-!
## Relations for S T^k in positive degree give the relation for S
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- From a splitting (k, l, ι) of V over V₀, the splitting of Hom(V,T) over Hom(V₀,T) with
frames J_T⁻¹⊗(k*J)ᵀ, 1⊗(l*J)ᵀ, 1⊗(J₀⁻¹ι*J)ᵀ; the first spans the maps killing k^⊥. -/
def homSource : (V.hom T).Splitting (V₀.hom T) (n' × p) where
  k := T.J⁻¹ ⊗ₖ (D.kᴴ * V.J)ᵀ
  l := 1 ⊗ₖ (D.lᴴ * V.J)ᵀ
  i := 1 ⊗ₖ (V₀.J⁻¹ * D.iᴴ * V.J)ᵀ
  gram_kk := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ll := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_lk := by
    rw [← conjTranspose_inj]
    simp [-gram_kl, conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ik := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_il := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  card_eq := by
    simp [D.card_eq]
    ring

/-! ### The mixed model on Hom(V,T) -/

/-- For an adelic n′×p matrix x, the map f ↦ f[x]: the zero term, along maps killing k^⊥, of
ϱ(x̃)f, where x̃ ∈ Hom(V,T) has x̃k = x and kills l, ι. -/
def homSlice (x : Matrix n' p (𝔸 E)) : 𝒮 (V.hom T) →L[ℂ] 𝒮 (V₀.hom T) :=
  (D.homSource T).zeroTerm ∘L ϱ (V.hom T) (matrixToVec (x * D.kCoord))

/-! ### The Levi and radical laws -/

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts of forms: products of minors, edges, arrows between spaces of forms

This file studies theta lifts between spaces of automorphic forms on unitary groups. Over the reals,
`Ω` assigns operators on a Fock space to the points of a pair of real unitary groups, and `e`, `e'`
are kernels on the two groups; the forms of parameter `l` are those of type `New.typeKernel l s`. A
half edge relates `e` to `e'` through a Fock vector `Φ` and its lifts; an edge does so in both
directions. Edges together with finite data give arrows, data for which the global lift sends forms
to forms. The lift is equivariant under the finite points. The transposed lift is the lift for the
swapped kernel, and the descent `y' ↦ conj (transposed lift of conj y')` is the adjoint of the lift.

## Main definitions and results

* `New.isJointHighest_prod_det_pow_staircaseWeight`: a product of powers of nested minors, one nest
  for each sign, is nonzero, harmonic for both groups, and a highest weight vector for the rows and
  for the columns.
* `New.ParamsCorrespond`, `New.jointHarmonic`: parameters `l`, `l'` that correspond at every
  infinite place, and a chosen product of joint harmonics (`New.IsJointHarmonic`) for them.
* `New.IsHalfEdge`, `New.IsEdge`: `e` is a cusp kernel, and the integral of `⟨Φ, Ω (x, 1) Φ⟩`
  against `conj e` is not zero. The lift with `Φ` of a form of type `e` is a form of type `e'` once
  it has a level. The lift with each polynomial Fock vector is a real convolution of it. An edge has
  this both ways.
* `New.ParamsCorrespond.isEdge_jointHarmonic`: for corresponding parameters the chosen product is
  an edge for the real Weil representation.
* `New.formLift`, `New.IsArrow`: the lift on forms, and the data φ for which it sends forms of type
  e to forms of type e'.
* `New.IsEdge.isArrow`, `New.IsEdge.isForm_star_lift_swap`: an edge tensored with any finite datum
  gives arrows in both directions, and the descent sends forms of type e' to forms of type e.

Notions from other files:
* `New.Space`, `New.Space.lift`: a hermitian space with a point, given by a matrix J over E and x in
  GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places; the theta
  lift h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg of y with datum φ.
* `New.Space.IsForm`, `New.typeKernel`: a form of type e is a bounded automorphic function that
  right convolution (`New.realConv`) with e fixes; `typeKernel l s` is the product over the infinite
  places of the kernels `dsKernel` with parameters l.
* `New.Fock.fockSpace`, `New.Fock.polyVector`, `New.Fock.piTensor`: the Fock space on ℂ^ι with its
  L¹ norm, the vector (polynomial times Gaussian) of a polynomial, and the product of Fock vectors
  in separate variables.
* `New.integratedRep`: for a representation π of U(diag ε) by bounded operators and a function f,
  the operator π(f) with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

## Relation to the literature

Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
-/

noncomputable section

/-!
## Products of minors

Explicit harmonic highest vectors in the polynomial (Fock) model: polynomials in variables
`X (a, c)`, with rows `a : n`, all of sign `1`, and columns `c : r` of signs `s c`.
-/

namespace New

/-!
## Edges: archimedean data for theta lifts

* `New.isHalfEdge_of_oscillatorPair`: a tensor product of joint harmonics for oscillator pairs is a
  half edge.
-/

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.InnerProductSpace _root_.Submodule _root_.LinearMap

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

/-- A chosen bilinear map (φ, y) ↦ L_φ y from data and forms of type e on S to forms of type e' on T
that agrees with the theta lift `New.Space.lift` whenever y is of rapid decay and its lift is such a
form. It is built from left inverses of the inclusions of these spaces of functions. -/
def formLift : X →ₗ[ℂ] S.Form e →ₗ[ℂ] T.Form e' :=
  (K.liftBilin.compl₂ (S.rapidFunctions.toSubmodule.subtype.leftInverse ∘ₗ
    (S.formSubmodule e).subtype)).compr₂ (T.formSubmodule e').subtype.leftInverse

variable {K e e'}

/-- Complex conjugation F ↦ conj(F), as a conjugate-linear map from forms of type e to forms of
type e', when e' is the conjugate of e. -/
def conjForm {e' : GInf E s → ℂ} (h : e' = star e) : S.Form e →ₗ⋆[ℂ] S.Form e' :=
  (starLinearEquiv ℂ).toLinearMap.restrict fun F hF ↦ by
    subst h
    exact hF.conj

/-- `conjForm h y` is the pointwise complex conjugate of `y`. -/
@[simp]
lemma coe_conjForm {e' : GInf E s → ℂ} (he' : e' = star e) (y : S.Form e) :
    (conjForm he' y : S.Form e') = fun g : G E s ↦ conj (y g) := rfl

namespace IsArrow

attribute [irreducible] formLift

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.CharUnramifiedAt end GRHReadable.New.CharUnramifiedAt
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-- The complex number χ(ϖ_w)·q_w^{N/2}, where N is the cardinality of n,
χ = `New.AutChar.spaceChar` a N is the Hecke character x ↦ a(x/x̄)υ(x)^{−N} and ϖ_w the chosen
uniformiser at w. -/
noncomputable def New.AutChar.frobValue {E : Type} [Field E] [CMType E] [WeilData E] (a : AutChar E)
    (n : Type*) [Fintype n] (w : FinPlace E) : ℂ :=
  (a.spaceChar (Fintype.card n)).atUniformizer w * √w.q ^ Fintype.card n

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.GRHReadable.New.CharUnramifiedAt
open _root_.Finset hiding card
open _root_.GRHReadable.Finset

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

@[simp]
lemma HeckeChar.norm_atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ‖χ.atUniformizer w‖ = 1 :=
  Circle.norm_coe _

/-! ### The Hecke polynomial of a character -/

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.LagrangianZeroTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals

Let `S` and `T` be hermitian spaces. The two unitary groups act by `New.SiegelWeil.splitWeil S T` on
the function space of `Hom(S, T)`. The file defines complete splittings of `S`, Lagrangians and the
zero term of a Lagrangian: the mean of `θ (ϱ z f)` over the maps `z : S → T` vanishing on it, adelic
modulo rational, where `ϱ z` is the Heisenberg translation by `z`. It computes the norm of the zero
term `P.lagrangian.zeroTerm T` of a splitting `P` under the parabolic, and bounds it along the
normalised torus of a second splitting. It then shows, by the Hecke maximum principle, that a
continuous invariant functional vanishes if it is dominated by the norms of the zero terms of the
vacuum and `rank T > rank S > 0`.

## Main definitions and results

* `New.SiegelWeil.CompleteSplitting S p`: splittings of `S` into `p` hyperbolic planes;
  `New.SiegelWeil.Lagrangian S`: Lagrangians. Every Lagrangian comes from a splitting
  (`New.SiegelWeil.Lagrangian.exists_completeSplitting`), and one is chosen for each
  (`New.SiegelWeil.Lagrangian.chosenSplitting`).
* `New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm`: the value `f[x]` in the model
  of a splitting, and the zero term `f[0]` of a Lagrangian, which depends on the Lagrangian only
  (`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`).
* `New.SiegelWeil.theta_normalisedTorus_le`: if `rank T > rank S`, an integrable bound for theta,
  uniform along the torus `New.SiegelWeil.normalisedTorus`.
* `New.SiegelWeil.norm_zeroTerm_parabolic_mul`: an element `g` with `g k = k a` multiplies the norm
  of the zero term by `√|det a| ^ rank T`.
* `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le`: an upper bound, along the normalised torus
  `New.SiegelWeil.normalisedTorus T P x`, for the zero term of a second splitting.
* `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm`: let `S` have even positive rank less than that of
  `T`, with summable zero terms. A continuous functional `ℓ` that is invariant under the group of
  `T` and is dominated, up to an additive constant, by the sum of the norms of the zero terms of the
  translated vacuum is zero.

Notions from other files:
* `New.pairWeil`: the representation `(g, h) ↦ a (det h) b (det g)⁻¹ ω (x ↦ h x g⁻¹)` of the product
  of the two adelic unitary groups on the function space of `Hom(S, T)`.
* `New.Space.Splitting.homSource`, `New.Space.Splitting.homSlice`: the splitting of `Hom(S, T)` over
  `Hom(S₁, T)` induced by a splitting of `S` over `S₁`, and the term `f ↦ f[x]` of its mixed model
  at an adelic matrix `x`.
* `New.Space.schrodingerOp`: the operator on `𝒮 V` attached to a function `Ψ` above a set of split
  places; the indicator `New.boxIndicator` gives the projection `New.Space.projOn` on the vacua
  there.

## Relation to the literature

Known; see `Lib.SiegelWeil.Formula.WeilRange` for sources.
-/

noncomputable section

/-!
## Splittings, Lagrangians and zero terms

A splitting `D : S.Splitting S₁ p` consists of dual isotropic frames `D.k`, `D.l` and an isometry
`D.i` from `S₁` to their complement; `θ _` on the space of rank zero turns a vector into a number.
-/

section Lagrangians

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Filling _root_.Subsingleton _root_.GRHReadable.New.Core _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

/-- The type of splittings of `S` into `p` hyperbolic planes with zero-dimensional complement, that
is, of decompositions `S = l E ^ p ⊕ k E ^ p` with dual isotropic frames `l`, `k`. -/
abbrev CompleteSplitting : Type := S.Splitting (stdSpace E Empty) p

/-- The Weil representation of the pair `(S, T)` on the function space of `Hom(S, T)`, twisted by
the character `upsilonU1 ^ (n / 2)` of `det h`, where `n` is the rank of `S` and `n / 2` is rounded
down. In `splitWeil S T (g, h)` the element `g` is in the group of `S` and `h` in that of `T`. For
split `S` this twist makes the group of `T` act on slices by substitution alone
(`New.SiegelWeil.mixedValue_splitWeil`). -/
abbrev splitWeil : G E s × G E t →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  pairWeil S T (1 * upsilonU1 ^ (card n / 2)) 1

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

lemma homSlice_zero : D₁.homSlice T 0 = (D₁.homSource T).zeroTerm := by
  ext
  simp [homSlice]

attribute [scoped simp] homSlice_zero

omit [WeilData E] [DecidableEq n] in
@[local simp↓]
lemma forall_colSpan_dot_eq_zero_iff {y : n → E} :
    (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔ Aᴴ *ᵥ y = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ h (A.col j) ⟨Pi.single j 1, A.mulVec_single_one j⟩, ?_⟩
  rintro h _ ⟨a, rfl⟩
  simp [star_mulVec_dotProduct, h]

variable (P : CompleteSplitting S p)
  (γ : U S.J)
  (x : p → ℕ)

/-- For `x : p → ℕ`, the operator `2 ^ (-d * rank T * ∑ i, x i) • splitWeil S T (P.levi (δ, 1), 1)`,
where `d` is the number of infinite places and `δ = New.Core.dyadicDiag x` is diagonal with entries
`2 ^ x i` at the infinite places and `1` at the finite places. -/
def normalisedTorus : 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  (((2 ^ Core.numInfPlaces E) ^ ∑ i : p, x i) ^ card m : ℂ)⁻¹ •
    splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)

/-- For a complete splitting `P` of `S`, the normalised torus operator `normalisedTorus T P x` on
the function space of `Hom(S, T)` is the identity at `x = 0`. -/
@[simp]
lemma normalisedTorus_zero : normalisedTorus T P 0 = 1 := by
  simp [normalisedTorus, dyadicDiag, ← Pi.one_def, Prod.mk_one_one]

end New.SiegelWeil

end Lagrangians

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`New.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `New.Core.numInfPlaces E` is the number of infinite places.
-/

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`New.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`New.SiegelWeil.maximum_principle` applies.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.WeilRange
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel sets and the Siegel–Weil formula in Weil's range

This file develops reduction theory for a hermitian space `S` split into `p` hyperbolic planes
(`P : New.SiegelWeil.CompleteSplitting S p`). It proves the Siegel–Weil formula for a space `T` of
rank greater than `2 p`. Write `a_x` for the Levi element `P.levi (Core.dyadicDiag x, 1)`, where
`New.Core.dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
finite places. Write `n(ν)` for `P.radicalElement 0 ν`. Siegel sets give the bound in the cusp used
in the proof of the formula.

## Main definitions and results

* `New.SiegelWeil.exists_compact_parabolic_normal_form`: a normal form `δ⁻¹ g = n(ν) a_x⁻¹ κ`
  adapted to a given rational Lagrangian.
* `New.SiegelWeil.exists_siegel_set`: every adelic point is `γ a_x κ` with `γ` rational, `x ≥ 0`,
  `κ` in a compact set.
* `New.SiegelWeil.exists_summable_zeroTerm_bound`: in Weil's range the zero terms
  `New.SiegelWeil.Lagrangian.zeroTerm`, composed with the normalised torus action
  `New.SiegelWeil.normalisedTorus` (`splitWeil S T`, the Weil representation on `𝒮 (S.hom T)`, of
  `a_x` scaled by `2 ^ (-d * card m * ∑ i, x i)`, with `d` the number of infinite places), are
  bounded by one summable function of the Lagrangian.
* `New.SiegelWeil.siegel_weil`: the mean of theta over `[U(T)]` is the sum of the zero terms.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.CompleteSplitting`: The splittings S = lE^p ⊕ kE^p into two isotropic frames l and
  k, which pair to p hyperbolic planes; `P.k` is the isotropic frame k and `P.kAdelic` is x⁻¹k, the
  same frame in standard coordinates.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.
* `New.SiegelWeil.Lagrangian.zeroTerm`: The zero term along a Lagrangian L, which is the value at 0
  (`New.SiegelWeil.mixedValue`) in the Schrödinger model of a chosen complete splitting with
  kE^p = L.

## Relation to the literature

Siegel–Weil formula in the convergent range. Here a split space of rank 2p is paired
with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM field `E`
with `WeilData E` (so it contains the 5040th roots of unity and E/E⁺ is unramified at the finite
places), and the Eisenstein series is written as a sum over Lagrangians. Source: A. Weil, Sur la
formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5; the
method of proof follows Andrianov (1979), Harris (1981), and P. Garrett, The Siegel-Weil formula in
the convergent range (notes, 2005).

Reduction theory, namely the existence of Siegel sets. The compactness criterion of Mahler that it
uses is from `Lib.Adelic.Reduction.FiniteVolume`.
-/

/-! ## Siegel sets and uniform summability of the zero terms -/

section SiegelSets

namespace New.SiegelWeil

open _root_.ENNReal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Core _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Int _root_.Finset.Int _root_.GRHReadable.New.G _root_.Subsingleton _root_.Set.Subsingleton
variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s}
  (T : Space E m t) (P : CompleteSplitting S p)

/-- Conjugation by the Levi element of the invertible adelic matrix `a` sends the element
`n(b) = P.radicalElement 0 b` of the unipotent radical to `n(a b a*)`. -/
@[local simp]
lemma radicalElement_eq_conj_levi (a : GL p (𝔸 E)) (b : Matrix p p (𝔸 E)) :
    P.radicalElement 0 (a.val * (b * a.valᴴ)) = MulAut.conj (P.levi (a, 1))
      (P.radicalElement 0 b) := by
  simp [↓P.levi_conj_radicalElement, mul_assoc]

end New.SiegelWeil

end SiegelSets

/-!
## The Siegel–Weil formula in Weil's range

`New.SiegelWeil.normalisedTorus T P x`, for `x : p → ℕ`, is the normalised action of the torus
element `diag (2 ^ x i)` (at the infinite places) of the Levi subgroup of `P`. Let `ℓ` be the
difference of the two sides of `New.SiegelWeil.siegel_weil`. Splitting off one isotropic line and
using induction on the rank of `S`, `ℓ ∘ normalisedTorus T P x` tends to `0` as any `x ι → ∞`.
Siegel sets turn this into a bound in the cusp, from which
`New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` gives `ℓ = 0`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.RallisInner.Doubling
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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
# Doubling: clean data, the doubling identity and the inner product formula

This file defines the doubled datum `New.SiegelWeil.doubleDatum` on `Hom(S ⊕ S⁻, T)`, clean data
(`New.SiegelWeil.IsClean`) and sharp data (`New.SiegelWeil.IsSharp`), for hermitian spaces `S`,
`T` of ranks `n`, `m`. It applies Siegel–Weil to `S ⊕ S⁻` to prove the doubling identity for
`2 n < m`. It then integrates that identity to the inner product formula before the choice of a
sharp datum. It also computes the coefficient of a vacuum at points supported above a set of
places (`New.SiegelWeil.weilMatrixCoeff_mul`) and constructs an integral isotropic frame.
Conventions: `New.G E s` is the adelic unitary group, a pair of an archimedean and a finite part;
`New.pairWeil S T a b` is the twisted Weil representation of `U(S) × U(T)` on the data
`𝒮 (S.hom T)`, with inner product `New.Space.dataInner`; `New.localLevel n A` consists of the
finite points that are integral at the places of `A`, and `New.stdLevel E n` of those integral at
all places, the stabiliser of `Ô ^ n`.

## Main definitions and results

* `New.SiegelWeil.integral_conj_theta_mul_theta`: the doubling identity for `2 n < m`:
  apply Siegel–Weil (`New.SiegelWeil.siegel_weil`) to `S ⊕ S⁻`; for a clean datum
  (`New.SiegelWeil.IsClean`) only the Lagrangians that are graphs of isometries contribute
  (`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero`, `New.SiegelWeil.zeroTerm_graphSplitting`).
* `New.SiegelWeil.inner_product_formula`: Rallis' inner product formula, obtained by integrating
  the doubling identity against two functions on `[U(S)]`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by signs s, a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the term of a Lagrangian L in the Siegel–Weil formula, the
  value at 0 in the Schrödinger model of a complete splitting along L.
* `New.Space.projOn`: the mean of the finite Heisenberg operators of the integral vectors above a
  set A of places and its conjugate; the data that it fixes are the vacua above A.

## Relation to the literature

Rallis inner product formula by doubling. Here only Weil's range is treated, with forms that are
rapidly decreasing rather than cuspidal. The boundary orbits are removed by the test datum. Source:
S. Rallis, L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428
(1992); the unitary unfolding is written out in Y. Liu (2011) Prop 2.3 and
Eischen–Harris–Li–Skinner 4.1.4.
-/

noncomputable section

section InnerProductFormula

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Filter _root_.ComplexConjugate _root_.Kronecker

namespace New.SiegelWeil

open _root_.GRHReadable.New.WeilData _root_.Fintype _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.Valued

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t}

/-- For a rational isometry `δ` of `S`, the splitting of `S ⊕ S⁻` into hyperbolic planes whose
Lagrangian is the graph `{(δ y, -y)}`; the dual frame spans `{(δ y, y)}`. Here `k` is the isotropic
frame, `l` the dual frame (`lᴴ J k = 1`), and the anisotropic part `i` is empty. -/
@[simp]
def graphSplitting (S : Space E n s) (δ : U S.J) : CompleteSplitting (S.sum S.neg) n where
  k := fromRows δ (-1)
  l := fromRows (δ : Matrix n n E) 1 * (2⁻¹ : E) • S.J⁻¹
  i := 0
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, mul_assoc]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, mul_assoc]
  gram_lk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, ← two_smul E, mul_assoc]
  gram_ii := by ext ⟨⟩
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp [two_mul]

/-! ### The coefficient of the vacuum -/

/-! ### An integral isotropic frame -/

end New.SiegelWeil

end InnerProductFormula

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.CompactLift.ThetaKernelDefs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup

section

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
  (V : Space E n s) (T : Space E n' s') (a b : AutChar E) (ea : InfinitePlace E → ℤ)
  (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

/-! ### The Fock polynomial and the finite Weil representation -/

/-- The finite Heisenberg operator `New.Space.finHeisenbergOp` of a vector x over the finite adeles,
restricted to the finite part 𝒮_f of 𝒮(V). -/
@[simps! apply_coe]
def Space.heisenbergFinPart (x : n → 𝔸f E) : Module.End ℂ V.finitePart :=
  LinearMap.restrict (V.finHeisenbergOp x) fun _ ↦ finHeisenbergOp_mem_finitePart x

/-- The Weil representation `pairWeil V T a b` at the finite points, restricted to the finite part
of 𝒮(Hom(V, T)). -/
@[simps! apply_apply_coe]
def pairWeilFinite : Gf E n × Gf E n' →* Module.End ℂ (V.hom T).finitePart where
  toFun p :=
    LinearMap.restrict (pairWeil V T a b ((1, p.1), 1, p.2)).1 fun f hf ↦ by
      -- Up to a scalar, `pairWeil` is `ω` at a point whose infinite part is trivial (`onHom_fin`).
      refine (finitePart _).smul_mem _ ?_
      erw [onHom_fin]
      exact omega_mem_finitePart _ hf
  map_one' := by
    ext
    simp [Prod.mk_one_one]
  map_mul' p q := by
    ext f : 2
    change _ = pairWeil V T a b _ (pairWeil V T a b _ f)
    simp [rep_apply_apply]

variable (n n' κ e) in
/-- An abstract theta kernel with data in S. It consists of a representation ω of G_f × G'_f on S,
and a linear map `jetMap` from S to linear maps from functions on `WeylIndex n κ` to functions on
`WeylIndex n' κ`, equivariant for the rational points Γ × Γ' in weight e on the source and ea on
the target; every datum has an open stabiliser. The subgroup K does not enter the fields: it is the
level at which `New.Kernel.lift` integrates. -/
structure Kernel (K : Subgroup (Gf E n)) (S : Type*) [AddCommGroup S] [Module ℂ S] where
  /-- The action of the finite points `G_f × G'_f` on the data. -/
  ω : Representation ℂ (Gf E n × Gf E n') S
  /-- The jet map of a datum, a linear map from vectors of rank `n` to vectors of rank `n'`. -/
  jetMap : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ
  /-- The jet map is equivariant for the rational points `Γ × Γ'`:
  `jetMap (ω (γ, δ) Φ) (weightRep κ e γ v) = weightRep κ ea δ (jetMap Φ v)`. -/
  equivariant (γ : U (stdSpace E n).J) (δ : U (stdSpace E n').J) (Φ : S) (v : WeylIndex n κ → ℂ) :
      jetMap (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace E n).weightRep κ e γ v) =
        (stdSpace E n').weightRep κ ea δ (jetMap Φ v)
  /-- Every datum Φ has an open stabiliser: `g ↦ ω g Φ` is invariant under an open subgroup. -/
  isOpen_stabilizer (Φ : S) : (rightStabilizer (ω · Φ)).IsOpen

end

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

@[local simp]
lemma Kernel.omega_omega (p q : Gf E n × Gf E n') (Φ : S) : k.ω p (k.ω q Φ) = k.ω (p * q) Φ := by
  simp

/-- Let `k` be an abstract theta kernel (`New.Kernel`) over a CM field `E`, with a representation
`ω` of `G_f × G'_f` on the data `S` and a jet map `jetMap` from data to linear maps from functions
on `WeylIndex n κ` to functions on `WeylIndex n' κ`. For a datum `Φ`, an algebraic form `φ` of
weight `(κ, e)` and `h ∈ G'_f`, the integrand `g ↦ jetMap(ω(g, h)Φ)(φ(g))` of the theta lift lies in
`New.smoothInvariants stdRatPoints`. In words, it is left invariant under the rational points
`U_n(E)`, and its stabiliser under right translation is open. -/
@[simp]
lemma Kernel.integrand_mem_smoothInvariants (Φ : S) (φ : AlgForm n κ e) (h : Gf E n') :
    (fun g : Gf E n ↦ k.jetMap (k.ω (g, h) Φ) (φ.val g)) ∈ smoothInvariants stdRatPoints := by
  obtain ⟨hφ_smooth, hφ_equiv⟩ := φ.property
  constructor
  · -- Left invariance: `φ` is equivariant, and `equivariant` at `(γ, 1)` absorbs `γ`.
    rintro _ ⟨γ, rfl⟩ g
    simpa [hφ_equiv γ] using k.equivariant γ 1 (k.ω (g, h) Φ) (φ.val g)
  · -- The stabiliser contains the open subgroup of the `a` that fix `φ` and for which `(a, 1)`
    -- fixes `Φ`.
    let L : Subgroup (Gf E n) :=
      rightStabilizer φ.val ⊓ comap (.inl _ _) (rightStabilizer fun g ↦ k.ω g Φ)
    have hL_open : IsOpen (L : Set (Gf E n)) :=
      .inter hφ_smooth ((k.isOpen_stabilizer Φ).preimage (.prodMk_left 1))
    refine L.isOpen_mono (fun a ha ↦ ?_) hL_open
    obtain ⟨ha_φ, ha_Φ⟩ := Subgroup.mem_inf.1 ha
    refine mem_rightStabilizer.2 fun g ↦ ?_
    have h_ω_eq : k.ω (g * a, h) Φ = k.ω (g, h) Φ := by
      simpa using mem_rightStabilizer.1 (Subgroup.mem_comap.1 ha_Φ) (g, h)
    rw [h_ω_eq, mem_rightStabilizer.1 ha_φ g]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isotypic spaces of eigenforms and attached Galois representations in every positive rank

This file treats algebraic modular forms on a definite unitary group and their attached Galois
representations. The statement `New.GaloisRep.SphericalCompat` asserts the existence of an attached
Galois representation and local–global compatibility at a place where the form is spherical.

## Overview of this theory

Let `ℓ` be a prime and `ι : ℂ ≃ ℚ̄_ℓ` a fixed isomorphism. Let `E` be a CM field with `New.WeilData`
(auxiliary adelic data). Let `f` be an eigenform of weight `κ`, with Hecke polynomials `P w` at
finite places `w`, on the unitary group of the standard definite hermitian space of rank `n ≥ 1`. A
continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` with non-degenerate trace form is `New.GaloisRep.Attached` to
`P` if, for each `ε > 0`, `det (X - r s)` is coefficientwise within `ε` of `ι(P w)` for most
Frobenii `s` at places `w` (`New.mostFrobenii`).

* `New.GaloisRep.sphericalCompat_std`: such an `r` exists. If `f` has maximal level at `w`, every
  such `r` is unramified or crystalline above `w`, with the Hodge–Tate jumps of `κ`; for split `w`
  the Hecke polynomial kills geometric Frobenius. `New.GaloisRep.Attached.trace_eq`: `P` determines
  `tr r`.
* `New.GaloisRep.Attached.local_global_of_eigencharacter`: let `w` be split (`w̄ ≠ w`) and `A` a
  place above it. Let `f` be a pro-`p` Iwahori eigenvector (`p` below `w`) with character
  `ξ = (ξᵢ)`, where `‖ξᵢ(ϖ)‖` is non-increasing for the uniformiser `ϖ`. Then `r` is of finite type
  at `A` (`New.GaloisRep.IsFiniteTypeAt`) and has the jumps of `κ`. Also `∏ (X - ι ξᵢ(x))` kills, in
  the sense of `New.GaloisRep.PolyKillsAt`, each `s` in the decomposition group with `s⁻¹` the
  `q^k`-th power on the residue field (`q` the residue cardinality, `k ≥ 0`). Here `x ∈ E_wˣ` has
  order `k` and local Artin symbol the class of `s`.
* `New.GaloisRep.Attached.isLabelledAt`: the first two conclusions also hold if `f` has a
  `New.HasProductLabel` at `w`. Then a polynomial built from the values of the label's tame
  characters kills each element of inertia, in the same sense.

These replace base change to `GL_n` (Labesse), Galois representations with local–global
compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
correspondence. Local polynomials kill but need not be characteristic. No Weil–Deligne
representation is built.

Plan. `Lib.Shimura`: models of signature `(1, n - 1)`, the congruence relation and, for odd `n`,
eigenvalues of forms with a cuspidal type in cohomology. `Lib.Cohomology`: base change, fixed point
formula. `Lib.PadicComparison`: cohomology above `ℓ` is crystalline; Hodge classes give jumps.
`Main.SeedRepresentation` cuts it to rank `n` by `KillingPolynomials`. `Main.OddRank`: all forms by
`ℓ`-adic limits (`WeightCongruence`, `Pseudocharacter`, `Lib.PadicHodge.Limit`), then fields with
Weil data by `Main.QuadraticStep` and `BaseChange`. `Main.ThetaLift`, `Main.AllRanks`: two lifts to
rank `2n + 1`, then cancel characters. `LocalGlobal`: tame base change down to the spherical case.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_std`: `New.GaloisRep.SphericalCompat` holds in every positive rank
  n. The proof lifts the eigenform to the odd rank 2n + 1 along two different characters and cancels
  the n + 1 extra characters from each of the two representations.
* `New.Patching.eigenformsAt`: forms spherical at `w` with given eigenvalues (no condition if `w` is
  not split).
* `New.Patching.Isotypic`: the isotypic spaces, each the `liminf` of the `New.Patching.eigenformsAt`
  over the places. They are kept by operators supported at one place
  (`New.Patching.Isotypic.map_mem`).
* `New.Patching.Isotypic.iSupIndep_val`: the isotypic spaces are independent.
* `New.Patching.Isotypic.galRep`, `New.Patching.Isotypic.attached_galRep`: a chosen Galois
  representation of an isotypic space, attached to its Hecke polynomials when the space is nonzero
  (`New.Patching.Isotypic.exists_attached`, `New.Patching.Isotypic.attached_galRep_of_exists`).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E: ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in
  the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.AutChar.HasWeight μ e ψ`: the character μ of U(1)(𝔸) has weight e and tame part ψ, that is
  μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) when u has integral finite part. From it,
  `HasWeight.toAlgebraic k j` is the algebraic Hecke character μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}, and
  `New.heckeCoeff χ ∅ w` is the value of a Hecke character χ at the chosen uniformiser of w.
* `New.IsTraceNondeg r`: the trace form on the span of the image of r is non-degenerate.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for sources.
-/

noncomputable section

/-!
## Attached Galois representations in every positive rank

The local clauses are `New.GaloisRep.IsGoodAt` (unramified or crystalline),
`New.GaloisRep.HasJumpsAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills a
Weil element: `P(r s) = 0` if ℓ is a unit at `A`, else `P` kills the Weil pairs of `s` along each
local datum at `A`). `New.mostFrobenii` is the filter of most Frobenii of degree one; a
`FrobeniusDatum` `y` gives a place `y.place` and a Frobenius element `y.frob` at it, and
`mostFrobeniiAt E g` also lets `y.frob` tend to `g`.
-/

section SphericalAllRanks

open _root_.GRHReadable.New _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.Metric _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

/-- The character of the finite ideles of an algebraic Hecke character `ω = (θ, n)`: its first
component `θ`. -/
abbrev New.AlgHeckeChar.heckeChar {E : Type} [Field E] [NumberField E] (ω : AlgHeckeChar E) :
    (𝔸f E)ˣ →* ℂˣ :=
  ω.val.1

end SphericalAllRanks

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.UnimodularCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable [WeilData E]

/-- The idele ȷκκ̄, with κ = `New.WeilData.scaleIdele`; its finite part is ȷαᾱ. -/
def invDifferentIdele (E : Type) [Field E] [CMType E] [WeilData E] : (𝔸 E)ˣ :=
  Units.map (toAdele (E := E)) (Units.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)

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
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.Slices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- The mixed Schrödinger–Fock model at the infinite places of a splitting `D` adapted at `1` in
the basis `t`. Its three blocks of directions are the real parts of `l tᴴ⁻¹`, `ι` and `k t`. The
slice at `a` is the translation by `l tᴴ⁻¹ a` followed by the map of Fock spaces that the zero term
induces (`New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq`). -/
@[local simp]
noncomputable def _root_.GRHReadable.New.Space.Splitting.IsAdapted.mixedModel (h : D.IsAdapted 1 t) :
    MixedModel (realSigns E s) (realSigns E s₀) (InfinitePlace E × p) := by
  -- `T` is the map of Fock spaces with `D.zeroTerm (V.integrated v f) = V₀.integrated (T v)
  -- (D.zeroTerm (V.projReal f))` (`hT`). The two laws of `slice` are tested against such vectors by
  -- `eq_of_integrated_zeroTerm_eq`.
  choose T hT using by simpa [↓ Splitting.slice] using h.exists_apply_zero_omega_integrated_eq
                         isMixedLaw_slice
  refine
    { L := realMatrix (D.lAdelic * t⁻¹.1ᴴ)
      K := realMatrix (D.kAdelic * t.1)
      I := realMatrix D.iAdelic
      slice a := T.comp (realHeisenbergOp (realMatrix (D.lAdelic * t⁻¹.1ᴴ) *ᵥ a))
      exists_decomp :=
        ⟨realMatrix (t.1ᴴ * D.lCoord), realMatrix D.iCoord, realMatrix (t⁻¹.1 * D.kCoord),
          fun y ↦ ?_⟩
      slice_realHeisenbergOp a a' w b v := eq_of_integrated_zeroTerm_eq h fun f ↦ ?_
      slice_vac a := eq_of_integrated_zeroTerm_eq h ?_ }
  · -- The real part of the adelic decomposition of the identity, read through the injective
    -- `realVec`.
    apply (injective_iff_map_eq_zero (realVec (E := E))).2 (by simp_all [realVec, funext_iff])
    have h_vec : (D.lAdelic * D.lCoord + D.iAdelic * D.iCoord + D.kAdelic * D.kCoord) *ᵥ realVec y =
        realVec y := by
      rw [add_rotate, add_comm (D.iAdelic * _), D.sum_frame_mul_coord_eq_one, one_mulVec]
    simpa [↓map_add, ↓ realVec_realMatrix_mulVec, ↓ conjTranspose_nonsing_inv, Matrix.mul_assoc,
      add_mulVec] using h_vec
  · -- Write the real bicharacter as the adelic one; then the claim is the adelic law
    -- `isMixedLaw_slice` at real vectors.
    have h_β (x y : InfinitePlace E × p → ℂ) :
        (stdAddChar E (toAdele (j / 2) * Star.star (realVec y) ⬝ᵥ realVec x) : ℂ) =
          (realHeisenberg 1).β x y := by
      simpa [↓ adelicHeisenberg] using! (adelicSum E (n := p) 1).beta_equiv (x, 0) (y, 0)
    rw [two_nsmul a, add_assoc a a a', ← h_β]
    simpa [← hT, ↓ conjTranspose_nonsing_inv, ↓ integrated_realHeisenbergOp,
      ↓ realVec_realMatrix_mulVec, mulVec_add, ↓ Splitting.slice, ↓ adelicHeisenberg,
      ↓ star_mulVec_dotProduct] using
      D.isMixedLaw_slice (t⁻¹.1ᴴ *ᵥ _)
        (D.lAdelic *ᵥ t⁻¹.1ᴴ *ᵥ _ + D.iAdelic *ᵥ _ + D.kAdelic *ᵥ t.1 *ᵥ _) _
  · -- The vacuum becomes the Gaussian.
    simpa [← hT, ↓ integrated_realHeisenbergOp, ↓ realVec_realMatrix_mulVec, ↓ Splitting.slice]
      using h.omega_projReal_of_isMixedLaw isMixedLaw_slice _

end AdaptedMixedModel

/-!
## The real part of the terms along a line in each space

`New.Exchange.lineTermReal` is the map of Fock spaces that the operator `New.Exchange.lineTerm`
induces at the infinite places: a slice of the real mixed model
`New.Space.Splitting.IsAdapted.mixedModel` of the splitting `New.Exchange.lineTermSplitting`, taken
at a point supported on the last coordinate.
-/

section TwoLineRealPart

open _root_.NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X]

/-- For base-adapted splittings `A` of `W'` over `W` and `X` of `V'` over `V` along lines, the real
part of the operator `lineTerm A X β a` (`β` selects one of its two models): the slice, in the real
mixed model of the splitting `lineTermSplitting A X β` of `Hom(W', V')` over `Hom(W, V)`, at the
point with coordinates `a` on the last coordinate (the line) and `0` elsewhere. -/
@[irreducible]
noncomputable def lineTermReal (β : Bool) (a : InfinitePlace E → ℂ) :
    Fock.fockSpace (realSigns E (homSigns s' t')) →L[ℂ]
      Fock.fockSpace (realSigns E (homSigns s t)) :=
  (isAdapted_lineTermSplitting A X β).mixedModel.slice fun p ↦ a p.1 * p.2.isRight.toNat

end TwoLineRealPart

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

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineGaussSums
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.schwartzBruhat end GRHReadable.New.schwartzBruhat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts

Let `s` be an integral `b × n` matrix over a semilocal field (`New.SemilocalField`) with compact
open subring `O`, and let `χ` be a character; where `χ` is tame (`TameLocalChar`), `invOnUnits χ` is
locally constant and `χ` has absolute value one on units of `O`. The file constructs the standard
pair of partners attached to `s`. Finally it describes the Fourier coefficients `H.centreCoeff T`
along a splitting `H` of a hermitian space `X` of an equivariant lift `𝒟`
(`New.Exchange.IsEquivariantLift`) on a space `M` of local data.

## Main definitions and results

* `New.stdColDatum`: `y ↦ χ⁻¹ (det (s y))` for integral `y` with `det (s y)` a unit of `O`, else
  zero.
* `New.stdRowDatum`: `x ↦ χ⁻¹ (det (s; x))` if `s` stacked on `x` lies in `GL_n(O)`, else zero.
* `New.areMatched_stdRowDatum_stdColDatum`: these two are partners (`New.AreMatched`): they are
  carried by the blocks of rows of `k⁻¹` and of columns of `k`, for `k ∈ GL_n(O)`, and their values
  there differ by the factor `χ (det k)`.
* `New.Exchange.map_shear_stdColDatum_eq`: if a linear form is invariant, on a space `M` of
  Schwartz–Bruhat functions, under the shears `y ↦ y + u z s y`, then it takes the same value on the
  standard datum `New.stdColDatum χ s` and on its composite with `y ↦ y + u r y`, when both lie in
  `M`, `s` is integral, `s u = 0` and `r u = 0`.
* `New.Exchange.exists_lineTerm_localDatum`: the operator `New.Exchange.lineTerm`, the term along a
  line split off each of two hermitian spaces, sends a standard datum for the large pair of spaces
  to a scalar times a standard datum for the small pair. The scalar at the adele `x` depends on
  `a = x κ⁻¹`, where κ is a fixed idele. It is zero unless `a` is integral outside `S ∪ S̄` and both
  `a` and `ϖ ā` are units of `O` at the set `S` of places where `χ` is read. Then it is
  `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, where `l β` is a nonzero constant for each of the two terms `β` and
  `|γ|²` is the inverse of the order of the residue ring.
* `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff`: the coefficient at a point is a linear
  functional of the datum. A shear of the datum by `z` along the centre of the radical multiplies it
  by the additive character at `S` of `tr (T_S z)`, where `T_S` is the component at `S` of the
  product of `T` with the inverse of the idele `invDifferentIdele E`.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.invOnUnits`: `χ⁻¹` on the units of `O`, zero elsewhere.
* `New.Space.Splitting.centreCoeff`: `H.centreCoeff T D g` is the mean of
  `ψ (tr (T M)) * D (H.radicalCentre M * g)` over adelic matrices `M` modulo rational ones;
  `H.radicalCentre M` has matrix `1 + H.kAdelic * (M - Mᴴ) * H.lCoord`.
* `New.Exchange.SplitTameChar`: A character ν of the idele classes of norm one with positive weight
  at every infinite place, whose tame part is non-trivial exactly on a non-empty finite set S of
  places disjoint from its conjugate.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` and
`Lib.SiegelWeil.SingularForms.UnimodularCoefficients` for sources.
-/

noncomputable section

/-! ## The standard pair of partners attached to an integral matrix -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.schwartzBruhat

variable {F : Type _} [SemilocalField F] {a b n : Type} [Fintype b] [DecidableEq b]
  [Fintype n] [DecidableEq n] (e : b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

/-! ### The standard functions -/

/-- A square matrix over `F` is primitive over the compact open subring `O = SemilocalField.O` of
`F` (integral, with an integral left inverse) if and only if it is integral and its determinant is a
unit of `O`. -/
lemma isPrimitiveMatrix_iff_int_and_unit_det {A : Matrix n n F} :
    IsPrimitiveMatrix O A ↔ IsIntMatrix O A ∧ IsIntegralUnit A.det :=
  -- The determinant of an integral left inverse inverts `A.det`; conversely, if `c * A.det = 1`,
  -- then `c` times the adjugate is an integral left inverse.
  ⟨fun ⟨hA, L, hL, h⟩ ↦ ⟨hA, hA.det_mem, L.det, hL.det_mem, by simp [← det_mul, h]⟩,
    fun ⟨hA, _, c, hc, h⟩ ↦
      ⟨hA, c • A.adjugate, hA.adjugate.smul hc, by simp [adjugate_mul, smul_smul, h]⟩⟩

variable {χ : MulChar F ℂ} {s : Matrix b n F} {Ψ : Matrix n b F → ℂ}

omit [Fintype b] [DecidableEq n] in
/-- If `Ψ` is locally constant with compact support in the matrices with a left inverse, then
`y ↦ Ψ yᵀ` is locally constant with compact support in the matrices with a right inverse. -/
lemma _root_.GRHReadable.Membership.mem.transpose_mem_schwartzBruhat (h : Ψ ∈ schwartzBruhat HasLeftInv) :
    (fun y : Matrix b n F ↦ Ψ yᵀ) ∈ schwartzBruhat fun x : Matrix b n F ↦ HasLeftInv xᵀ :=
  schwartzBruhat.comp h transpose transpose_transpose fun _ hx ↦ hx

omit [DecidableEq n] in
/-- A locally constant function that vanishes off the primitive matrices has compact support and
vanishes off the matrices with a left inverse. -/
lemma schwartzBruhat.mem_of_support_isPrimitiveMatrix (h : IsLocallyConstant Ψ)
    (hs : ∀ y : Matrix n b F, Ψ y ≠ 0 → IsPrimitiveMatrix O y) :
    Ψ ∈ schwartzBruhat HasLeftInv := by
  refine ⟨h, isCompact_O.matrix.closure_of_subset fun y hy ↦ (hs y hy).1, fun y hy ↦ ?_⟩
  obtain ⟨-, L, -, hL⟩ := hs y hy
  exact ⟨L, hL⟩

/-! ### Supports, and the identity of partners -/

/-! ### The tame case: local constancy and compact support -/

end New

/-! ## Shear invariance of linear forms on the standard datum -/

/-! ## Terms along a line as Gauss sums -/

/-!
## Fourier coefficients of an equivariant lift as functionals of the datum

Here `S = 𝔠.ramifiedPlaces`, and `componentsAt 𝔠` takes the components of an adele at `S`.

* `New.Exchange.IsEquivariantLift.apply_shear`: translation by an element supported on `S ∪ S̄` that
  is a shear at `S` corresponds to a shear of the datum.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Flip
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals

For hermitian spaces `V`, `W`, the Weil representation on the data space of `Hom(V, W)` gives the
action `New.pairWeil V W` of the two unitary groups and the theta kernel `New.pairTheta V W`.
Taking adjoints identifies this pair with the pair `(W, V⁻)`, where `V⁻ = New.Seesaw.flipSpace V`
has the signs opposite to those of `V`. This file gives the effect of the adjoint on Weil actions,
on theta kernels and on the polynomial vectors of the Fock model (`New.flipPoly`). For theta
kernels `New.modKernel` built from functions on matrices modulo an ideal `𝔪`, the flip is expressed
by a finite Fourier transform.

## Main definitions and results

* `New.flipCoords`: the adjoint, twisted by the idele `New.flipIdele`, as a change of coordinates
  `New.CoordChange`; it depends on a unit `c` of `Ô` with `c̄ c = -1`. `New.Seesaw.flipSpace` is the
  opposite space `V⁻`.
* `New.flipCoords_map_pairWeil`, `New.exists_theta_flipCoords_map_eq_mul`,
  `New.flipCoords_map_schrodingerOp`: it intertwines the actions of the pairs once the characters
  are changed, keeps the theta functional up to a number of modulus one, and moves a datum to the
  conjugate places.
* `New.exists_pairTheta_flip`: the resulting identity of theta kernels, after a change of point.
* `New.Modulus.exists_modKernel_flip`: a kernel `New.modKernel` of (V, S) as a constant times a
  kernel of (S, T), where V has the signs opposite to T.
* `New.Exchange.exists_conj_modKernel_eq_swap`: the complex conjugate of a kernel of (S, T) as a
  kernel of (T, S).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Modulus`: a nonzero ideal 𝔪 of O_E prime to its complex conjugate; `𝔪.ResidueRing` is O_E/𝔪,
  `𝔪.generator` a finite idele generating 𝔪 in Ô, equal to 1 off 𝔪, and `𝔪.primAddChar` the
  primitive additive character x ↦ ψ_f(ȷαᾱ x / 𝔪.generator) of O_E/𝔪.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New

/-!
## The adjoint flip on Weil actions and theta kernels

The change of coordinates `New.flipCoords`, its effect on Weil actions and theta kernels, the
opposite space `New.Seesaw.flipSpace`, and its effect on the polynomial vectors of the Fock model
(`New.flipPoly`, `New.realMap_flipCoords_polyVector`).
-/

section Flip

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.New.stdLattice _root_.Fintype _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.G _root_.Int _root_.GRHReadable.New.Weil _root_.MvPolynomial

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  {s : n → ℤˣ} {t t' : a → ℤˣ} {c : (Ô E)ˣ} (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s) (V' : Space E a t')

/-- For a unit `c` of `Ô` and a sign `t`, the idele with component `t` at every infinite place and
finite part `c α / ᾱ`, where `α` is the finite idele of the Weil data. -/
@[simps! -isSimp val]
def flipIdele (c : (Ô E)ˣ) (t : ℤˣ) : (𝔸 E)ˣ :=
  MulEquiv.prodUnits.symm (t.map (castRingHom (InfinitePlace E → ℂ)).1, c.map (Ô E).subtype * α *
    star α⁻¹)

/-- The opposite space of the space V with matrix J and point x: it has matrix −J and the opposite
signs. Its point is x scaled by the idele (1, ūᾱ/α), where u = `New.Weil.normNegOne` is a fixed
unit of Ô with ūu = −1. -/
@[simps -isSimp]
def Seesaw.flipSpace : Space E a (-t) where
  J := -V.J
  x := .scalar a (star (flipIdele normNegOne 1)) * V.x
  gram_point := by
    -- The scalar is `1` at the infinite places, where the signs change with `J`; its finite part
    -- has norm `-1`, which makes up for the sign of `-J`.
    simp [Matrix.map_neg, V.gram_point, stdForm, ← smul_eq_diagonal_mul, ← diagonal_smul,
      val_flipIdele, Prod.ext_iff, _root_.funext_iff]
    grind [star_normNegOne_mul_self, star_mul, star_one, α.mul_inv]

end Flip

/-!
## Flipped and conjugate theta kernels modulo an ideal

A theta kernel `New.modKernel` S T a b 𝔪 D P g h is attached to spaces S, T, characters a, b of
[U(1)], a function D on matrices modulo 𝔪 and a polynomial P. A kernel of one pair is written as a
constant times a kernel of the reversed pair.

The idea: the indicator of a class modulo 𝔪 comes from a translate of the vacuum, and after the flip
this translate is the datum of an additive character modulo 𝔪. Throughout υ is
`New.WeilData.upsilonU1`, and a constant is controlled only through the square of its modulus.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.DescentVanishing
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing theta descents for unitary groups: Fourier coefficients and periods

This file defines the predicate `New.SiegelWeil.DescentsVanish`, the vanishing of all theta descents
of a function on `U(V)(𝔸)` to `U(W)(𝔸)` for data that are vacua above given places. It studies the
Fourier coefficients of theta lifts between unitary groups along the centre of the unipotent
radical. These coefficients are written as sums over rational frames. Then, for an invertible Gram
matrix, Witt's theorem writes them as integrals modulo a stabiliser.

## Main definitions and results

* `New.SiegelWeil.DescentsVanish`: the descents of `Y` vanish for all data that are vacua above the
  places of `S`.
* `New.Space.Splitting.centreCoeff_integral_eq_tsum`: the coefficient at `j β` keeps the frames `x`
  with Gram matrix `β`.
* `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`: split `V = V″ ⊕ V°` into blocks of
  ranks `n₁` and `n₂`. Let `o₁` be the frame of `V″` and `I(h)` the period over `[U(V°)]` of the
  right translate by `h`. The vanishing of a Fourier coefficient of the descents makes `I`, times a
  weight, orthogonal to every additive character of the frame `h⁻¹ o₁` that ignores its components
  at the places of `T` and their conjugates, hence, by Stone–Weierstrass, to every continuous
  function of these characters. On the support of the weight `I` is such a function, so it vanishes
  there.

Notions from other files:
* `New.𝒮`: the Banach space of data on which the Weil representation of a hermitian space acts;
  `New.Space.projOn` projects it on the vectors that are vacua above a set of finite places and
  their conjugates.
* `New.pairTheta W V a b f`: the theta kernel on `U(W)(𝔸) × U(V)(𝔸)` of a datum `f` on `Hom(W, V)`,
  twisted by the characters `a`, `b` of `U(1)`. `New.pairThetaKer` bundles it, and `New.Space.lift`
  for `(pairThetaKer W V a b).swap` integrates a function on `U(V)(𝔸)` against it.
* `New.Space.Splitting.radicalCentre`: the parametrisation of the centre of the unipotent radical by
  adelic `p × p` matrices; `centreCoeff T F g` is the mean of `ψ (tr (T M)) * F (z M * g)` over the
  `M` modulo rational matrices, `z` being this parametrisation.
* `New.WeilData.upsilonU1`: the restriction of the splitting character υ to the norm-one ideles.

## Relation to the literature

Known result: Fourier coefficients of theta lifts as periods over stabilisers. Here a single
non-degenerate coefficient of a theta lift to a split unitary group is unfolded once by Witt's
theorem. Hence a form on the definite U(n) orthogonal to the theta kernels of the split space has
zero period over the complementary unitary group. Source: P. Walls, The theta correspondence,
periods of automorphic forms and special values of standard automorphic L-functions, arXiv
1501.01565 (2015), Prop. 2.1.1; S. Rallis, On the Howe duality conjecture, Compositio Math. 51
(1984) 333–399.
-/

/-! ## Vanishing of descents -/

/-!
## Fourier coefficients of a theta integral via rational frames

Fourier coefficients of the theta lift of `y` from `U(V)` to `U(W)`, where `W` has the splitting `D`
(`New.Space.Splitting`) with isotropic frames of rank `p`. The element `j` of `E` is the imaginary
element of `New.WeilData`.
-/

/-!
## Vanishing of periods over a block subgroup

`stdSpace E n` is the definite space with Gram matrix `1`, and `(stdSpace E n).Γ` is its group of
rational points. `(stdSpace ..).quotMeasure` is the measure on the quotient by it. `New.G.blockEmb`
is the block-diagonal embedding of `U(n₁) × U(n₂)` in `U(n)`. The three groups are those of `V″`,
`V°` and `V = V″ ⊕ V°`.

The Fourier coefficient at the unit matrix is unfolded and integrated over `[U(n₂)]`
(`DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero`). Then the datum is varied, and the
Stone–Weierstrass theorem replaces the characters `ψ_u` by a continuous function `χ` of them that
equals the complex conjugate of the period wherever `frameWeight` is nonzero, so
`frameWeight · |I|²` has integral zero.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.G _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.GRHReadable.AddChar _root_.AddChar

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

variable (E) in
/-- The matrix whose columns are the basis vectors of the first block of the splitting
`n₁ ⊕ n₂ ≃ n`. In the comments below this frame is written `o₁`. -/
noncomputable def firstFrame : Matrix n n₁ (𝔸 E) := (inclMatrix E (o ∘ .inl)).map toAdele

/-- The frame `h⁻¹ o₁`, where `o₁` stands for `firstFrame E o`. -/
noncomputable def movedFrame (h : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) :=
  h⁻¹.adeleMatrix * firstFrame E o

/-- The value `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})` at a frame `x`, with `ψ` the standard additive
character, `δ = invDifferentIdele E` an idele whose finite part generates the inverse different, and
the components of the sum at the places of `T` and their conjugates replaced by zero. -/
noncomputable def frameChar [WeilData E]
    (T : Set (FinPlace E)) (x : Matrix n n₁ (𝔸 E)) (u : n × n₁ → 𝔸 E) :
    Circle :=
  stdAddChar E (invDifferentIdele E * ((1 - idemAdele T.conjClosure) * u ⬝ᵥ matrixToVec x : 𝔸 E))

/-- The weight `vac[α₀ x] = |e(α₀ x)|²` of a frame `x`, with `e = vacuumFn` the vacuum function on
adelic vectors and `α₀ = scaleIdele E`. It is called the slice of the vacuum below: up to a nonzero
constant, it is what the vacuum datum contributes to the term of a frame in the theta kernel. -/
noncomputable def frameWeight [WeilData E] (x : Matrix n n₁ (𝔸 E)) : ℝ :=
  ‖vacuumFn ((scaleIdele E : 𝔸 E) • matrixToVec x)‖ ^ 2

omit [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
@[fun_prop] lemma continuous_movedFrame : Continuous (movedFrame (E := E) o) := by
  unfold movedFrame
  fun_prop

omit [DecidableEq n] [DecidableEq n₁] in
@[fun_prop] lemma continuous_frameChar [WeilData E] (T : Set (FinPlace E)) :
    Continuous (frameChar (n := n) (n₁ := n₁) T) := by
  unfold frameChar
  fun_prop [matrixToVec]

@[fun_prop] lemma continuous_frameWeight [WeilData E] :
    Continuous (frameWeight (E := E) (n := n) (n₁ := n₁)) :=
  (isVacuum_vacuumFn (s := 1).cont.comp (by fun_prop [matrixToVec])).norm.pow 2

end New.SiegelWeil
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.TightFrames
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Scale of theta Taylor series, tight frames, jet series along lines

Let `P` be parameters, `d = P.d` and `K = ℚ(i√d)`. The file fixes the scale at which Taylor series
of theta functions are taken, and it builds theta functions from tight frames. For a space `V` with
all signs `1` and `f` in `New.Space.finitePart`, the function `New.Space.entireTheta f` is entire on
`ℂ^(places × n)`. A tight frame of length `M` is a finite family of vectors `y` of the lattice `𝔞₀`,
counted with multiplicities, such that `∑ y, (y† z) y = M z` for all `z` in `ℂ^places`, where `y`
stands for the vector of its images `τ y` under the CM type and `y† z = ∑ τ, conj (τ y) * z τ`.

## Main definitions and results

* `New.Parameters.areaScale` is `√(2π / √d)`, and `New.Parameters.periodFactor` is `vacuumRoot`
  divided by the unit of `New.CMLattice.chowla_selberg`.
* `New.Parameters.jetScale`: the scale `periodFactor * areaScale / cmPeriod`.
* `New.Parameters.isTightFrame_pow`: the powers of a primitive `q₁`-th root of unity are a tight
  frame of length `q₁`.
* `New.Space.taylor_line_eq_subst_jetSeries`: the Taylor series of `z ↦ entireTheta f (a • z)` on
  the line spanned by a vector `v` is the restriction of `jetSeries V a f`.
* `New.Parameters.IsResolutionProduct`: the theta functions of the rational translates of a vector
  are products of translated entire functions of linear forms; `IsResolutionProduct.theta_translate`
  and `IsResolutionProduct.jetSeries_translate` give their theta values and Taylor series.
* `New.Parameters.exists_isResolutionProduct_of_isTightFrame`: a product of monomial sections,
  pulled back along a tight frame, is the theta function of a vector with integral values.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`. The CM field `E = P.E s` is generated over `K` by a primitive `q₁`-th root
  of unity `ζ`, `q₁ = P.q₁ s`, and `Φ τ : E →+* ℂ` is the embedding of its CM type at the infinite
  place `τ`.
* `New.finiteImage`: for a family `γ` in `E`, the finite adeles `α⁻¹ γ k`, with `α = P.α s` the
  idele of the fractional ideal `𝔞₀`; so `finiteImage id y ∈ Ô E` says that `y` lies in
  `𝔞₀ = E ∩ α Ô`.
* `New.PadicPlace`: a `p`-adic place of `ℂ`, that is, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`.
* `New.Space.entireTheta`: for `f` in the space `𝒮 V` of a hermitian space `V`, the function
  `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real vector `y` in Fock coordinates, with `θ` the theta
  functional `V.θ` and `ϱ` the Heisenberg representation `V.ϱ`.
* `finVec x`: the adelic vector with finite part `α x` and real part zero. So
  `V.ϱ (finVec (finiteImage γ)) f` is the translate of `f` by the finite image of `γ`.
* `New.CMLattice`: a lattice `C.Λ` in `ℂ`, stable under the integers of `K`, with a marked point of
  order two. Its hermitian form is `C.hermitianForm l z = (π / A) * conj l * z`, with `A = C.area`
  the area of a period parallelogram, and `C.twistedTranslate m l g` is the translate
  `z ↦ g (z + l)` times the Gaussian factor of the form `m • C.hermitianForm`. A section of degree
  `m` is multiplied by `C.multiplier l ^ m` under this translation for `l` in `C.Λ`, where
  `C.multiplier l` is a number of absolute value one.
* `pullForm φ B`: the pull-back `(u, v) ↦ B (φ u) (φ v)` of a form along a linear map `φ`.
* `New.Space.jetSeries`: the series whose coefficient of `z ^ k` is `a ^ |k| / k!` times the theta
  functional of `v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ k`.

## Relation to the literature

A product of monomial sections of a CM curve, pulled back along a tight frame at scale `a / δ̄`, for
an integer `δ` of `K` and a point `a` of the lattice of the curve, is the theta function of a vector
of the finite part, by Fourier inversion. The theta value and the jet series of each rational
translate are the products of those of the translated sections. The values of the vector are
products of torsion values of monomials, so they are integral at every `p`-adic place. Eutactic
stars (sets of vectors that form a tight frame), the isogeny formula for theta functions and
integrality via torsion values are known from the literature. Related work: Conway–Sloane,
Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic L-functions and theta
functions with CM, 2006; Mumford, On the equations defining abelian varieties I, 1966.
-/

noncomputable section

/-! ## The CM curve and the constants fixing the scale -/

section PeriodDefs

open _root_.Real _root_.NeZero

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-- The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`.
See `latticeModule_cmCurve`. -/
def cmCurve : CMLattice P.d :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose

/-- The period of `K`: a nonzero complex number `Ω₀`, fixed once, such that the lattice of `cmCurve`
is `Ω₀ 𝓞_K`. See `latticeModule_cmCurve`. -/
def cmPeriod : ℂˣ :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose

/-- The number `u` chosen in the Chowla–Selberg formula `CMLattice.chowla_selberg` for
`cmCurve`. See `norm_iota_chowlaSelbergUnit` and `area_mul_norm_chowlaSelbergUnit_sq`. -/
def chowlaSelbergUnit : ℂ := P.cmCurve.chowla_selberg.choose

/-- The number `√(2π / √d)`, as a unit of `ℂ`. -/
def areaScale : ℂˣ := Units.mk0 √(2 * π / √P.d) (by simp [pi_nonneg, ne])

end New.Parameters

end PeriodDefs

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.MatchingPartners
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.schwartzBruhat end GRHReadable.New.schwartzBruhat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matched functions, sections over GL cosets and same-section pairs of matrix functions

This file studies functions on matrices over a finite product F of non-archimedean local fields with
integers O (`New.SemilocalField`). For k in GL_n(F) and n = b ⊔ a, write y_k = `New.firstCols e k`
for the block of columns b of k and x_k = `New.invLastRows e k` for the block of rows a of k⁻¹. A
matrix is primitive (`New.IsPrimitiveMatrix O`) if it is integral with an integral left inverse.

## Main definitions and results

* `New.Rows.areMatched_block`: the block determinant functions `New.Rows.blockRowDatum` and
  `New.Rows.blockColDatum` are matched functions.
* `New.localSection χ y`: a linear functional that is the sum of χ(det g) Ψ(y g) over
  representatives g of GL_b(F)/GL_b(O) (`New.IsCommonCosetRep`,
  `New.exists_linearMap_eq_sum_and_isCommonCosetRep`) when that sum is finite;
  `New.exists_isPrimitiveMatrix_localSection_eq` computes it for Ψ with primitive support.
* `New.sameSectionPairs`: the pairs (Φ, Ψ) of Schwartz–Bruhat functions, Φ(x) zero unless xᵀ has a
  left inverse and Ψ(y) zero unless y has one, such that the section of y ↦ Φ(yᵀ) at x_kᵀ is χ(det
  k) times that of Ψ at y_k; GL_n(F) acts on them (`New.sameSectionPairs.translate_mem`).
* `New.sameSectionPairs.exists_linear_factor`: a linear map of Φ that is invariant under Φ ↦ χ(det
  g) Φ(g ·) depends, on same-section pairs, only on Ψ.
* `New.AreMatched.mem_sameSectionPairs`: for tame `χ` (`New.TameLocalChar`) and locally constant
  `Ψ`, matched functions over O form a same-section pair (`New.sameSectionPairs`).

Notions from other files:
* `New.AreMatched`: Φ vanishes off the matrices x_k = `New.invLastRows` (last rows of k⁻¹), Ψ off
  the y_k = `New.firstCols` (first columns of k), k in GL_n(O), and Φ(x_k) = χ(det k) Ψ(y_k).
* `New.TameLocalChar`: A finite ring R, a surjection π: O → R with kernel ϖO, and a primitive
  character η (`New.Exchange.IsPrimitiveMulChar`) with η∘π equal to χ⁻¹ on units, 0 on non-units.
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent ϖ in O that is invertible in F, and `New.IsValuationPair O`.

## Relation to the literature

See `New.Determinant.Exchange.ExplicitMatching` and `New.Determinant.Exchange.TheoremForPartners`
for related work. See `Lib.Adelic.Hecke.ClassSums` for sources.
-/

noncomputable section

/-!
## Matched functions from block determinant functions

On the open cell of matrices with invertible square block, Jacobi's identity for complementary
minors makes the block determinant functions matched functions.
-/

/-! ## Sections over GL cosets and the space of same-section pairs -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.schwartzBruhat _root_.GRHReadable.New.SemilocalField _root_.Finsupp

variable {F : Type} [SemilocalField F]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]

/-- On the complex functions on a type `ι` there is a linear functional equal to `f ↦ ∑ i, f i` on
the functions with finitely many nonzero values. -/
lemma exists_linearMap_eq_sum (ι : Type*) :
    ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ,
      ∀ (t : Finset ι) (f : ι → ℂ), (∀ i : ι, f i ≠ 0 → i ∈ t) → ℓ f = ∑ i ∈ t, f i := by
  -- Extend the sum of all values from finitely supported functions to all functions.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ, ℓ ∘ₗ lcoeFun = linearCombination ℂ 1 :=
    lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective (linearCombination ℂ 1)
  refine ⟨ℓ, fun t f hf ↦ ?_⟩
  simpa [linearCombination_onFinset] using LinearMap.congr_fun hℓ (onFinset t f hf)

variable (n) in
/-- Let `O` be the ring of integers of the semilocal field `F` (`SemilocalField.O`), and `intGL b O`
the subgroup `GL_b(O)` of `GL_b(F)`. The matrices `r q` represent the cosets `q` in
`GL_b(F)/GL_b(O)`, and each `n × b` matrix `y` with a left inverse has `y * r q` primitive (entries
in `O`, with a left inverse over `O`) for exactly one `q`, and likewise `y * (r q)⁻¹`. -/
structure IsCommonCosetRep (r : GL b F ⧸ intGL b (O : Subring F) → GL b F) : Prop where
  /-- `r q` lies in the coset `q`. -/
  coe_eq (q : GL b F ⧸ intGL b O) : (r q : GL b F ⧸ intGL b O) = q
  /-- If `y` has a left inverse, exactly one representative makes `y * r q` primitive. -/
  existsUnique_mul (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val)
  /-- If `y` has a left inverse, exactly one representative makes `y * (r q)⁻¹` primitive. -/
  existsUnique_mul_inv (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val⁻¹)

variable (F b n) in
/-- For a semilocal field `F` with ring of integers `O` there are representatives `r q` of the
cosets `q` in `GL_b(F)/GL_b(O)` such that, for every `n × b` matrix `y` with a left inverse, exactly
one `q` makes `y * r q` primitive and exactly one makes `y * (r q)⁻¹` primitive
(`IsCommonCosetRep n r`). -/
lemma exists_isCommonCosetRep : ∃ r : GL b F ⧸ intGL b O → GL b F, IsCommonCosetRep n r := by
  -- Each left coset has a symmetric representative `r q` (`exists_invTransposeGL_inv_eq`). On
  -- these, inversion agrees with the inverse transpose `invTransposeGL`, which permutes the left
  -- cosets.
  have exists_symm (q : GL b F ⧸ intGL b O) :
      ∃ g : GL b F, (g : GL b F ⧸ intGL b O) = q ∧ (invTransposeGL g)⁻¹ = g := by
    obtain ⟨k, hk, h_symm⟩ :
        ∃ k ∈ intGL b O, invTransposeGL q.out⁻¹ = invTransposeGL k * q.out * k :=
      exists_invTransposeGL_inv_eq isValuationPair q.out
    refine ⟨q.out * k, by simp [hk], ?_⟩
    rw [map_mul, _root_.mul_inv_rev, ← map_inv _ q.out, h_symm, mul_assoc, inv_mul_cancel_left]
  choose r r_mk r_symm using exists_symm
  -- Some `y * u` is primitive, and then `y * g` is primitive exactly for `g` in the coset of `u`.
  have exists_coset (y : Matrix n b F) (hy : HasLeftInv y) : ∃ u : GL b F, ∀ g : GL b F,
      IsPrimitiveMatrix O (y * g.val) ↔ u⁻¹ * g ∈ intGL b O := by
    obtain ⟨u, -, hu⟩ := isValuationPair.exists_isPrimitiveMatrix_mul hy
    refine ⟨u, fun g ↦ ?_⟩
    simpa [y.mul_assoc] using hu.mul_iff.trans (isPrimitiveMatrix_iff_mem_intGL (u⁻¹ * g))
  refine ⟨r, r_mk, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨u, prim_iff⟩ := exists_coset y hy
    have mul_iff (q : GL b F ⧸ intGL b O) : IsPrimitiveMatrix O (y * (r q).val) ↔ q = ↑u := by
      rw [prim_iff, ← QuotientGroup.eq, r_mk, eq_comm]
    simp only [mul_iff, existsUnique_eq]
  · -- Apply `invTransposeGL` to `u⁻¹ * (r q)⁻¹`: the condition says that `r q` lies in the coset
    -- of `invTransposeGL u`.
    obtain ⟨u, prim_iff⟩ := exists_coset y hy
    have mul_inv_iff (q : GL b F ⧸ intGL b O) :
        IsPrimitiveMatrix O (y * (r q).val⁻¹) ↔ q = ↑(invTransposeGL u) := by
      rw [← coe_units_inv, prim_iff, ← invTransposeGL_mem_intGL, map_mul, map_inv, map_inv, r_symm,
        ← QuotientGroup.eq, r_mk, eq_comm]
    simp only [mul_inv_iff, existsUnique_eq]

/-- There are representatives `r q` of the cosets `q` in `GL_b(F)/GL_b(O)` and a linear functional
`ℓ` on the complex functions on `GL_b(F)` such that `ℓ f = ∑ q, f (r q)` when only finitely many of
the values `f (r q)` are nonzero, and, for every `n × b` matrix `y` with a left inverse, exactly one
`q` makes `y * r q` primitive and exactly one makes `y * (r q)⁻¹` primitive. -/
lemma exists_linearMap_eq_sum_and_isCommonCosetRep :
    ∃ (ℓ : (GL b F → ℂ) →ₗ[ℂ] ℂ) (r : GL b F ⧸ intGL b O → GL b F),
      (∀ (t : Finset (GL b F ⧸ intGL b O)) (f : GL b F → ℂ),
        (∀ q : GL b F ⧸ intGL b O, f (r q) ≠ 0 → q ∈ t) → ℓ f = ∑ q ∈ t, f (r q)) ∧
      IsCommonCosetRep n r := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_sum (GL b F ⧸ intGL b O)
  obtain ⟨r, hr⟩ := exists_isCommonCosetRep (F := F) (b := b) (n := n)
  exact ⟨ℓ ∘ₗ LinearMap.funLeft ℂ ℂ r, r, fun t f hf ↦ hℓ t (fun q ↦ f (r q)) hf, hr⟩

variable (F b n) in
/-- A linear functional on all functions on `GL b F`, chosen from
`exists_linearMap_eq_sum_and_isCommonCosetRep`. It extends the finite sum of the values at the
representatives `commonCosetRep` (`commonCosetSum_eq_sum`). -/
def commonCosetSum : (GL b F → ℂ) →ₗ[ℂ] ℂ :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose

variable (F b n) in
/-- The representatives of the cosets of `GL b O` in `GL b F` that are chosen from
`exists_linearMap_eq_sum_and_isCommonCosetRep` together with `commonCosetSum`
(`isCommonCosetRep_commonCosetRep`). -/
def commonCosetRep : GL b F ⧸ intGL b O → GL b F :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose_spec.choose

/-- `commonCosetSum f` is the sum of the values of `f` at the representatives, when the nonzero
values are indexed by a finite set `t` of cosets. -/
lemma commonCosetSum_eq_sum (f : GL b F → ℂ) (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, f (commonCosetRep F b n q) ≠ 0 → q ∈ t) :
    commonCosetSum F b n f = ∑ q ∈ t, f (commonCosetRep F b n q) :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (n := n)).choose_spec.choose_spec.left t f ht

/-- The chosen matrices `commonCosetRep` represent the cosets of `GL_b(O)` in `GL_b(F)`. For each
`n × b` matrix `y` with a left inverse, exactly one of them, `r`, makes `y * r` primitive, and
exactly one makes `y * r⁻¹` primitive (`IsCommonCosetRep`). -/
lemma isCommonCosetRep_commonCosetRep : IsCommonCosetRep n (commonCosetRep F b n) :=
  exists_linearMap_eq_sum_and_isCommonCosetRep.choose_spec.choose_spec.right

/-- For `y` with a left inverse, exactly one of the chosen coset representatives `r` makes `y * r`
primitive (integral with an integral left inverse). -/
lemma existsUnique_isPrimitiveMatrix_mul_commonCosetRep {y : Matrix n b F} (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (commonCosetRep F b n q).val) :=
  isCommonCosetRep_commonCosetRep.existsUnique_mul y hy

/-- For a character `χ` of `F` and an `n × b` matrix `y`, the section at `y` is the functional
sending `Ψ` to `commonCosetSum` of `g ↦ χ (det g) * Ψ (y * g)` on `GL b F`, that is, to the sum of
this function over representatives of `GL_b(F)/GL_b(O)` when the sum is finite
(`localSection_eq_sum`). -/
def localSection (χ : MulChar F ℂ) (y : Matrix n b F) : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ :=
  commonCosetSum F b n ∘ₗ LinearMap.mulLeft ℂ (fun g : GL b F ↦ χ g.val.det) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun g : GL b F ↦ y * g.val

/-- The section of `Ψ` at `y` is the sum of `χ (det r) * Ψ (y * r)` over the chosen matrices `r`
indexed by `GL_b(F)/GL_b(O)` (`commonCosetRep`), when the indices with `Ψ (y * r) ≠ 0` lie in a
finite set `t`. -/
lemma localSection_eq_sum (χ : MulChar F ℂ) (y : Matrix n b F) (Ψ : Matrix n b F → ℂ)
    (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, Ψ (y * (commonCosetRep F b n q).val) ≠ 0 → q ∈ t) :
    localSection χ y Ψ =
      ∑ q ∈ t, χ (commonCosetRep F b n q).val.det * Ψ (y * (commonCosetRep F b n q).val) :=
  commonCosetSum_eq_sum (fun g : GL b F ↦ χ g.val.det * Ψ (y * g.val)) t fun q hq ↦
    ht q (right_ne_zero_of_mul hq)

/-- Same-section pairs (compare matched functions, `AreMatched`): pairs `(Φ, Ψ)` of
Schwartz–Bruhat functions, on the matrices `x` such that `xᵀ` has a left inverse and on the matrices
with a left inverse, such that for every `k` the section of `y ↦ Φ yᵀ` at `(invLastRows e k)ᵀ` is
`χ (det k)` times the section of `Ψ` at `firstCols e k` (`mem_sameSectionPairs_iff`). -/
def sameSectionPairs (χ : MulChar F ℂ) (e : b ⊕ a ≃ n) :
    Submodule ℂ ((Matrix a n F → ℂ) × (Matrix n b F → ℂ)) :=
  Submodule.prod (schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ)
      (schwartzBruhat HasLeftInv) ⊓
    (LinearMap.pi fun k : GL n F ↦
      (localSection χ (invLastRows e k)ᵀ ∘ₗ LinearMap.funLeft ℂ ℂ transpose).coprod
        (-(χ k.val.det • localSection χ (firstCols e k)))).ker

/-- `(Φ, Ψ)` is a same-section pair if and only if both functions are locally constant with compact
support, `Φ` in the `x` such that `xᵀ` has a left inverse and `Ψ` in the `y` with a left inverse,
and for each `k` the coset sum `localSection` of `y ↦ Φ yᵀ` at the transposed last rows of `k⁻¹` is
`χ (det k)` times that of `Ψ` at the first columns of `k`. -/
lemma mem_sameSectionPairs_iff {χ : MulChar F ℂ} {e : b ⊕ a ≃ n} {Φ : Matrix a n F → ℂ}
    {Ψ : Matrix n b F → ℂ} :
    (Φ, Ψ) ∈ sameSectionPairs χ e ↔
      Φ ∈ schwartzBruhat (fun x : Matrix a n F ↦ HasLeftInv xᵀ) ∧
      Ψ ∈ schwartzBruhat HasLeftInv ∧
      ∀ k : GL n F, localSection χ (invLastRows e k)ᵀ (fun y : Matrix n a F ↦ Φ yᵀ) =
        χ k.val.det * localSection χ (firstCols e k) Ψ := by
  simp [sameSectionPairs, LinearMap.ker_pi, add_neg_eq_zero, LinearMap.funLeft, Function.comp_def,
    and_assoc]

/-- Let `y` have a left inverse. There is `g` in `GL b F` such that `y * g` is primitive and, for
every `Ψ` that vanishes off the primitive matrices, the section of `Ψ` at `y` is the one term
`χ (det g) * Ψ (y * g)`. -/
lemma exists_isPrimitiveMatrix_localSection_eq (χ : MulChar F ℂ) (y : Matrix n b F)
    (hy : HasLeftInv y) :
    ∃ g : GL b F, IsPrimitiveMatrix O (y * g.val) ∧
      ∀ Ψ : Matrix n b F → ℂ, (∀ x : Matrix n b F, Ψ x ≠ 0 → IsPrimitiveMatrix O x) →
        localSection χ y Ψ = χ g.val.det * Ψ (y * g.val) := by
  -- Exactly one representative `r` makes `y * r` primitive, and only it counts in the sum.
  obtain ⟨q, hq, hq_unique⟩ := existsUnique_isPrimitiveMatrix_mul_commonCosetRep (n := n) hy
  refine ⟨commonCosetRep F b n q, hq, fun Ψ hΨ ↦ ?_⟩
  simpa using localSection_eq_sum χ y Ψ {q} fun p hp ↦ by simp [hq_unique p (hΨ _ hp)]

/-- In a semilocal field with ring of integers `O` and uniformiser `ϖ`, the element `1 - ϖ t` is a
unit of `O` for every `t` in `O`. -/
lemma isIntegralUnit_one_sub_uniformizer_mul {t : F} (ht : t ∈ O) :
    IsIntegralUnit (1 - (ϖ : Fˣ) * t) := by
  -- With `x = ϖ t`, the multiples of `1 - x` by `O` form a compact set. It contains the
  -- `1 - x ^ k`, and so their limit `1`.
  set x : F := (ϖ : Fˣ) * t with hx
  have hx_mem : x ∈ O := mul_mem ϖ_mem ht
  have h_closed : IsClosed ((fun s : F ↦ s * (1 - x)) '' (O : Subring F)) :=
    (isCompact_O.image (continuous_mul_const (1 - x))).isClosed
  have h_geom (k : ℕ) : 1 - x ^ k ∈ (fun s : F ↦ s * (1 - x)) '' (O : Subring F) :=
    ⟨∑ i ∈ Finset.range k, x ^ i, sum_mem fun i _ ↦ pow_mem hx_mem i, geom_sum_mul_neg x k⟩
  -- The powers `x ^ k = ϖ ^ k * t ^ k` tend to zero, because `t ^ k` stays in the compact `O`.
  have h_pow : Filter.Tendsto (fun k : ℕ ↦ x ^ k) Filter.atTop (nhds 0) := by
    refine Filter.tendsto_def.2 fun U hU ↦ ?_
    have h_tube : ∀ᶠ c : F in nhds 0, ∀ u ∈ (O : Subring F), c * u ∈ U :=
      isCompact_O.eventually_forall_of_forall_eventually fun u _ ↦
        (continuous_mul.tendsto' (0, u) 0 (zero_mul u)).eventually_mem hU
    filter_upwards [isTopologicallyNilpotent_ϖ.eventually h_tube] with k hk
    simpa [hx, mul_pow] using hk (t ^ k) (pow_mem ht k)
  have h_lim : Filter.Tendsto (fun k : ℕ ↦ 1 - x ^ k) Filter.atTop (nhds 1) := by
    simpa using h_pow.const_sub 1
  exact ⟨sub_mem (one_mem O) hx_mem, h_closed.mem_of_tendsto h_lim (.of_forall h_geom)⟩

/-- The units of the ring of integers `O` of a semilocal field `F` form an open subset of `F`. -/
lemma isOpen_setOf_isIntegralUnit : IsOpen {x : F | IsIntegralUnit x} := by
  -- If `s * x = 1`, then `s * z` lies in `1 - ϖ O` for integral `z` near `x`.
  refine isOpen_iff_mem_nhds.2 fun x ⟨x_int, s, s_int, hs⟩ ↦ ?_
  let τ (z : F) : F := (ϖ⁻¹ : Fˣ) * (1 - s * z)
  have hτ : τ ⁻¹' (O : Subring F) ∈ nhds x :=
    (isOpen_O.preimage (by fun_prop)).mem_nhds (by simp [τ, hs])
  filter_upwards [isOpen_O.mem_nhds x_int, hτ] with z z_int hz
  obtain ⟨-, w, w_int, hw⟩ : IsIntegralUnit (s * z) := by
    simpa [τ] using isIntegralUnit_one_sub_uniformizer_mul hz
  exact ⟨z_int, w * s, mul_mem w_int s_int, by rwa [mul_assoc]⟩

omit [DecidableEq n] in
/-- The primitive `n × a` matrices over a semilocal field (entries in the ring of integers `O`, with
a left inverse over `O`) form a closed and open set. -/
lemma isClopen_setOf_isPrimitiveMatrix : IsClopen {y : Matrix n a F | IsPrimitiveMatrix O y} := by
  constructor
  · -- The set is the projection of the compact set of integral pairs `(y, L)` with `L * y = 1`.
    let K : Set (Matrix n a F × Matrix a n F) :=
      {y | IsIntMatrix O y} ×ˢ {L | IsIntMatrix O L} ∩ {p | p.2 * p.1 = 1}
    have hK : IsCompact K := (isCompact_O.matrix.prod isCompact_O.matrix).inter_right
      (isClosed_eq (by fun_prop) (by fun_prop))
    have h_image : {y : Matrix n a F | IsPrimitiveMatrix O y} = Prod.fst '' K :=
      Set.ext fun y ↦ by simp [K, IsPrimitiveMatrix, and_assoc]
    simpa only [h_image] using (hK.image continuous_fst).isClosed
  · -- If `L * y = 1`, then for integral `z` near `y` the determinant of `L * z` is a unit of `O`.
    refine isOpen_iff_mem_nhds.2 fun y ⟨y_int, L, L_int, hL⟩ ↦ ?_
    have h_int : IsOpen {z : Matrix n a F | IsIntMatrix O z} := isOpen_O.matrix
    have h_det : IsOpen {z : Matrix n a F | IsIntegralUnit (L * z).det} :=
      isOpen_setOf_isIntegralUnit.preimage (by fun_prop)
    filter_upwards [h_int.mem_nhds y_int, h_det.mem_nhds (by simp [hL])] with z z_int hz
    obtain ⟨-, L', L'_int, hL'⟩ : IsPrimitiveMatrix O (L * z) :=
      isPrimitiveMatrix_iff_int_and_unit_det.2 ⟨L_int.mul z_int, hz⟩
    exact ⟨z_int, L' * L, L'_int.mul L_int, by rwa [L'.mul_assoc]⟩

/-- A matrix `x` consists of the rows `a` of `k⁻¹` (`invLastRows`) for some `k` in `GL n O` exactly
when `xᵀ` is primitive (integral, with an integral left inverse). -/
lemma exists_eq_invLastRows_iff_isPrimitiveMatrix (e : b ⊕ a ≃ n) (x : Matrix a n F) :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔ IsPrimitiveMatrix O xᵀ :=
  (exists_invLastRows_iff_transpose e).trans (isValuationPair.exists_firstCols_iff _)

end New

/-! ## Matched functions as same-section pairs -/

namespace New.AreMatched

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.schwartzBruhat

/-- Let `Φ` and `Ψ` be matched for `χ` over the subring `O` (`AreMatched`): they vanish off the
matrices `invLastRows e k` and `firstCols e k` respectively, and `Φ (invLastRows e k) = χ (det k) *
Ψ (firstCols e k)` for `k` in `intGL n O`. Let `i` be in `intGL n O` and `j` in `GL n R`. Suppose
`invLastRows e j = invLastRows e i`. Suppose also that `firstCols e j`, the columns of `j` in the
block `b`, is primitive. Then `Φ (invLastRows e j) = χ (det j) * Ψ (firstCols e j)`. -/
lemma apply_invLastRows_eq_of_isPrimitiveMatrix {R a b n : Type} [CommRing R] [Fintype a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {O : Subring R} {e : b ⊕ a ≃ n}
    {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ} (hΦΨ : AreMatched O e χ Φ Ψ)
    {i j : GL n R} (hi : i ∈ intGL n O) (h_rows : invLastRows e j = invLastRows e i)
    (hj_prim : IsPrimitiveMatrix O (firstCols e j)) :
    Φ (invLastRows e j) = χ j.val.det * Ψ (firstCols e j) := by
  classical
  -- Both blocks of columns span the kernel of the common rows, so they differ by some `g`.
  have h_span {k l : GL n R} (hkl : invLastRows e l = invLastRows e k) :
      firstCols e l * (invFirstRows e l * firstCols e k) = firstCols e k :=
    firstCols_mul_invFirstRows_mul e l (by rw [hkl, invLastRows_mul_firstCols])
  have h_inv {k l : GL n R} (hkl : invLastRows e l = invLastRows e k) :
      invFirstRows e k * firstCols e l * (invFirstRows e l * firstCols e k) = 1 := by
    rw [Matrix.mul_assoc, h_span hkl, invFirstRows_mul_firstCols]
  let g : GL b R := ⟨invFirstRows e j * firstCols e i, invFirstRows e i * firstCols e j,
    h_inv h_rows.symm, h_inv h_rows⟩
  have h_cols : firstCols e j * g.val = firstCols e i := h_span h_rows
  -- `g` is integral, since it carries primitive columns to primitive columns.
  have hg : g ∈ intGL b O := by
    rw [← isPrimitiveMatrix_iff_mem_intGL, ← hj_prim.mul_iff, h_cols]
    exact isPrimitiveMatrix_firstCols e hi
  -- By `det_fromRows_invLastRows`, the determinant of the rows `invFirstRows e j` stacked on the
  -- common rows times `det j` is `1`, and times `det i` is `det g`.
  have h_det : i.val.det = j.val.det * g.val.det := by
    let s : Matrix n n R := ((invFirstRows e j).fromRows (invLastRows e i)).submatrix e.symm id
    have h_j : s.det * j.val.det = 1 := by
      simp only [s, ← h_rows, det_fromRows_invLastRows, invFirstRows_mul_firstCols, det_one]
    have h_i : s.det * i.val.det = g.val.det := det_fromRows_invLastRows e i (invFirstRows e j)
    rw [← h_i, ← mul_assoc, mul_comm j.val.det, h_j, one_mul]
  calc Φ (invLastRows e j)
    _ = χ j.val.det * (Ψ (firstCols e j * g.val) * χ g.val.det) := by
      rw [h_rows, hΦΨ.apply_eq i hi, h_cols, h_det, map_mul, mul_right_comm, mul_assoc]
    _ = χ j.val.det * Ψ (firstCols e j) := by rw [hΦΨ.right_mul g hg]

variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] {F : Type} [SemilocalField F] {χ : MulChar F ℂ} {e : b ⊕ a ≃ n}
  {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}

/-- If `Φ` and `Ψ` are matched functions over the ring of integers `O` of `F` (`AreMatched`), then
`y ↦ Φ yᵀ` vanishes off the primitive matrices (integral, with an integral left inverse). -/
lemma isPrimitiveMatrix_of_apply_transpose_ne_zero (hΦΨ : AreMatched O e χ Φ Ψ) (y : Matrix n a F)
    (hy : Φ yᵀ ≠ 0) : IsPrimitiveMatrix O y :=
  (exists_eq_invLastRows_iff_isPrimitiveMatrix e yᵀ).1 (hΦΨ.supp_left yᵀ hy)

/-- Let `F` be a semilocal field with ring of integers `O` (`SemilocalField.O`), and `χ` a tame
character of `F`. Let `e : b ⊕ a ≃ n` mark `b` as the first and `a` as the last indices. Let `Φ` and
`Ψ` be matched functions over `O` (`AreMatched`): they vanish off the rows `a` of `k⁻¹`
(`invLastRows e k`) and off the columns `b` of `k` (`firstCols e k`), for `k` in `GL n O`, and `Φ
(invLastRows e k) = χ (det k) * Ψ (firstCols e k)`. If `Ψ` is locally constant, so is `y ↦ Φ yᵀ`. -/
lemma isLocallyConstant_comp_transpose (hχ : TameLocalChar χ) (hΦΨ : AreMatched O e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant fun y : Matrix n a F ↦ Φ yᵀ := by
  -- The function vanishes off the primitive matrices. These form an open set, the image of the
  -- compact `intGL n O` under `k ↦ (invLastRows e k)ᵀ`, and the pullback of the function to
  -- `intGL n O` is the locally constant `G`.
  intro s
  let G : GL n F → ℂ := fun k ↦ Ψ (firstCols e k) / invOnUnits χ k.val.det
  have hG : IsLocallyConstant G := (hΨ.comp_continuous (by fun_prop)).div
    (hχ.isLocallyConstant_invOnUnits.comp_continuous Units.continuous_val.matrix_det)
  have hΦG (k : GL n F) (hk : k ∈ intGL n O) : Φ (invLastRows e k) = G k := by
    obtain ⟨-, h_unit⟩ :=
      isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL k).2 hk)
    have h_inv : invOnUnits χ k.val.det = (χ k.val.det)⁻¹ := by rw [invOnUnits, ite_eq_left h_unit]
    simp only [G, h_inv, hΦΨ.apply_eq k hk, div_inv_eq_mul, mul_comm]
  -- The preimage of `s` is the open set `U` less the closed set `C` of primitive matrices at which
  -- the value lies outside `s`.
  let U : Set (Matrix n a F) := {y | IsPrimitiveMatrix O y} ∪ (fun _ ↦ (0 : ℂ)) ⁻¹' s
  let C : Set (Matrix n a F) := (fun k ↦ (invLastRows e k)ᵀ) '' ({k | k ∈ intGL n O} \ G ⁻¹' s)
  have hU : IsOpen U := isClopen_setOf_isPrimitiveMatrix.isOpen.union (IsLocallyConstant.zero s)
  have h_compact : IsCompact ({k : GL n F | k ∈ intGL n O} \ G ⁻¹' s) :=
    (isCompact_intGL isCompact_O).diff (hG s)
  have hC : IsClosed C := (h_compact.image_of_continuous fun k ↦ (invLastRows e k)ᵀ).isClosed
  have mem_C (y : Matrix n a F) : y ∈ C ↔ IsPrimitiveMatrix O y ∧ Φ yᵀ ∉ s := by
    constructor
    · rintro ⟨k, ⟨hk, hks⟩, rfl⟩
      refine ⟨(exists_eq_invLastRows_iff_isPrimitiveMatrix e _).1 ⟨k, hk, rfl⟩, ?_⟩
      rwa [transpose_transpose, hΦG k hk]
    · rintro ⟨hy, hys⟩
      obtain ⟨k, hk, hyk⟩ : ∃ k ∈ intGL n O, yᵀ = invLastRows e k :=
        (exists_eq_invLastRows_iff_isPrimitiveMatrix e yᵀ).2 hy
      refine ⟨k, ⟨hk, ?_⟩, by simp only [← hyk, transpose_transpose]⟩
      rwa [hyk, hΦG k hk] at hys
  have h_preimage : (fun y : Matrix n a F ↦ Φ yᵀ) ⁻¹' s = U \ C := by
    ext y
    by_cases hy : IsPrimitiveMatrix O y
    · simp [U, mem_C, hy]
    · have h_zero : Φ yᵀ = 0 :=
        not_not.1 (mt (hΦΨ.isPrimitiveMatrix_of_apply_transpose_ne_zero y) hy)
      simp [U, mem_C, hy, h_zero]
  simpa only [h_preimage] using hU.sdiff hC

/-- Let `F` be a semilocal field with ring of integers `O` (`SemilocalField.O`) and `χ` a tame
character of `F`. Let `Φ`, on `a × n` matrices, and a locally constant `Ψ`, on `n × b` matrices, be
matched functions over `O`. Then `(Φ, Ψ)` is a same-section pair (`sameSectionPairs`): both
functions are Schwartz–Bruhat, and for every `k` in `GL n F` the coset sum `localSection` of
`y ↦ Φ yᵀ` at `(invLastRows e k)ᵀ` is `χ (det k)` times that of `Ψ` at `firstCols e k`. -/
lemma mem_sameSectionPairs (hχ : TameLocalChar χ) (hΦΨ : AreMatched (O : Subring F) e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : (Φ, Ψ) ∈ sameSectionPairs χ e := by
  -- Both functions are locally constant and vanish off the primitive matrices.
  have hΦ_prim : ∀ y : Matrix n a F, Φ yᵀ ≠ 0 → IsPrimitiveMatrix O y :=
    hΦΨ.isPrimitiveMatrix_of_apply_transpose_ne_zero
  have hΨ_prim (y : Matrix n b F) (hy : Ψ y ≠ 0) : IsPrimitiveMatrix O y :=
    (isValuationPair.exists_firstCols_iff e).1 (hΦΨ.supp_right y hy)
  refine mem_sameSectionPairs_iff.2 ⟨(mem_of_support_isPrimitiveMatrix
    (hΦΨ.isLocallyConstant_comp_transpose hχ hΨ) hΦ_prim).transpose_mem_schwartzBruhat,
    mem_of_support_isPrimitiveMatrix hΨ hΨ_prim, fun k ↦ ?_⟩
  -- Each section is one value (`exists_isPrimitiveMatrix_localSection_eq`), at the primitive
  -- matrices `(invLastRows e k)ᵀ * g` and `firstCols e k * u`. These are the blocks (the first
  -- transposed) of one `j ∈ GL_n(F)` with `det j * det g = det k * det u`, and the rows
  -- `invLastRows e j` are also those of an integral `i`.
  obtain ⟨g, hg, section_left⟩ := exists_isPrimitiveMatrix_localSection_eq χ (invLastRows e k)ᵀ
    (hasLeftInv_invLastRows_transpose e k)
  obtain ⟨u, hu, section_right⟩ := exists_isPrimitiveMatrix_localSection_eq χ (firstCols e k)
    ⟨invFirstRows e k, invFirstRows_mul_firstCols e k⟩
  -- Over the subring `⊤` every invertible matrix is integral.
  obtain ⟨j, -, hj_cols, hj_rows, hj_det⟩ : ∃ j ∈ intGL n (⊤ : Subring F),
      firstCols e j = firstCols e k * u.val ∧
      invLastRows e j = (transposeGL g).val * invLastRows e k ∧
      j.val.det * (transposeGL g).val.det = k.val.det * u.val.det :=
    exists_firstCols_eq_mul e k ⊤ u (by simp [mem_intGL]) (transposeGL g) (by simp [mem_intGL])
      (by simp [mem_intGL])
  have hj_rowsT : (invLastRows e j)ᵀ = (invLastRows e k)ᵀ * g.val := by simp [hj_rows]
  obtain ⟨i, hi, hji⟩ :=
    (exists_eq_invLastRows_iff_isPrimitiveMatrix e (invLastRows e j)).2 (by rwa [hj_rowsT])
  calc localSection χ (invLastRows e k)ᵀ (fun y ↦ Φ yᵀ)
    _ = χ g.val.det * Φ (invLastRows e j) := by
      rw [section_left _ hΦ_prim, ← hj_rowsT, transpose_transpose]
    _ = χ (j.val.det * (transposeGL g).val.det) * Ψ (firstCols e j) := by
      simp [hΦΨ.apply_invLastRows_eq_of_isPrimitiveMatrix hi hji (by rwa [hj_cols]), mul_assoc,
        mul_left_comm]
    _ = χ k.val.det * localSection χ (firstCols e k) Ψ := by
      rw [section_right Ψ hΨ_prim, hj_det, hj_cols, map_mul, mul_assoc]

end New.AreMatched

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RemovingPlanes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

section ChangeOfSpace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.G

variable {E : Type} [Field E] [CMType E] {n a : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] {s : n → ℤˣ} {t : a → ℤˣ}

attribute [mk_iff] IsForm Space.IsAutomorphic

end ChangeOfSpace

/-!
## Descent of the exchange identity along hyperbolic planes

The identity passes from `(W ⊕ H, V ⊕ H, U)` to `(W, V, U)` by taking constant terms along the new
isotropic line. On the side of `U` only the zero vector contributes
(`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`); on the side of `V ⊕ H` the constant term is a
cone integral. Throughout, `New.Exchange.realSlice A U 0` gives the zero term along `A` of real
data.
-/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.TheoremForPartners
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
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

/-- Multiplying the argument by a unit `ε` of `O` divides the second of two matched functions by
`χ ε ^ card b`, the value of `χ` at the determinant of the scalar matrix `ε` of size `b`. -/
lemma _root_.GRHReadable.New.AreMatched.right_eq_pow_mul_apply_smul {R : Type} [CommRing R] {O : Subring R}
    {σ : b ⊕ r ≃ n} {χ : MulChar R ℂ} {Φ : Matrix r n R → ℂ} {Ψ : Matrix n b R → ℂ}
    (h : AreMatched O σ χ Φ Ψ) (ε : Oˣ) (X : Matrix n b R) :
    Ψ X = χ ε ^ card b * Ψ ((ε.val : R) • X) := by
  have h_smul : (ε.val : R) • X = X * scalar b (ε.val : R) := by simp [← ext_iff, mul_comm]
  rw [h_smul, mul_comm]
  simpa [eq_comm] using h.right_mul _ ⟨.scalar b ε, rfl⟩ X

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
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleCombinations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Graded lattices, integrality away from q and admissible combinations of translates

This file provides tools for the computations at the finite places of the seesaw. A grading
(`New.Grading`) presents a hermitian space `V` as `X` plus a string of `s` basis vectors, and
`New.gradedLatticeBasis` is an explicit basis of a lattice in it, unimodular when `N = π π̄`.
Integrality lemmas handle numbers integral away from `q` and `l`-adic units.
`New.Seesaw.IsAdmissibleCombination v A n d p B z` says that `z = ∑ r(x) v(x)` with `r` finitely
supported in `A`, denominator `d` away from `n`, and size `B` when `p` holds. Moved vacua
(translates of the vacuum vector of the Weil representation, moved by a finite unitary element) and
the values of the operators `V.schrodingerOp` attached to functions modulo `𝔪` are such
combinations of translates.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.isUnimodular_gradedLatticeBasis_gram`: if `N = π π̄`, the Gram matrix of
  `New.gradedLatticeBasis` is hermitian and invertible over every subring.
* `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix`: for `N > 0` the form is
  congruent over `ℂ` to a diagonal of signs, `(s + 1) / 2` of them negative.
* `New.Seesaw.IsAdmissibleCombination.bind`: substitution; denominators and sizes multiply. The
  rules for scalars, bilinear maps and pure tensors follow from it.
* `New.Seesaw.isAdmissibleCombination_weil_vacElem`,
  `New.Seesaw.isAdmissibleCombination_schrodingerOp`: moved vacua and the values of
  `V.schrodingerOp` are admissible combinations of translates.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.gradedGram e N`: the Gram matrix of X plus a string of length s: the identity on X; string
  vectors a, b with a + b = s − 1 pair to 1, or to −N if a = b.
* `New.finMultiplier`: for g in the finite adelic unitary group `New.Gf`,
  Δ_f(g) = υ(det u)|det u|^(−1/2), with υ the splitting character of the Weil data and u a chosen
  invertible matrix with uÔⁿ = Ôⁿ ∩ g⁻¹Ôⁿ.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Lattices of graded spaces and admissible coefficients

* `New.Seesaw.IsSplitSquarefree`: `N = π π̄`, where `π` is a uniformiser at the places of `P` and a
  unit elsewhere, and no place of `P` has its conjugate in `P`.

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

/-! ## Integrality away from q and above a prime l -/

namespace New

variable {E : Type} [Field E] [CMType E] {q l c d k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact l.Prime]

/-- Let the automorphic character `a` of the norm-one adeles have weight `e` (its exponents at the
infinite places) and tame part `ψ` (its characters of the residue fields), and let the finite adelic
unitary point `g` be integral above `l`. Then the value of `a` at `New.detFin s g`, the determinant
of `(1, g)` in the unitary group of signature `s`, has norm `1` under every ring homomorphism
`ι : ℂ → ℂ_l`. -/
lemma AutChar.HasWeight.norm_apply_detFin_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} {a : AutChar E}
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {s : n → ℤˣ} [ha : a.HasWeight e ψ] (hg : g ∈ integralAbove n l) :
    ‖ι (a.val (detFin s g))‖ = 1 := by
  -- By `norm_padic_eq_prod` the norm is a product of powers of the norms of `det g` at primes above
  -- `l`, where `det g` is a unit.
  have h_unit (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ι.comp (Φ τ)) (detFin s g).val.2‖ = 1 := by
    let w : FinPlace E := placeOfEmb (ι.comp (Φ τ))
    have h_val : Valued.v ((detFin s g).val.2 w) = Valued.v ((1 : 𝔸f E) w) := by
      simp [mem_intGL_iff_det.1 (hg w (natCast_mem_placeOfEmb _))]
    simpa using (norm_adeleExtension_eq_iff _ 1).2 h_val
  simp only [ha.norm_padic_eq_prod ι (detFin s g) (by simp [funext_iff]), h_unit, one_zpow,
    Finset.prod_const_one]

end New

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

/-!
## Moved vacua as admissible combinations

A translate of the vacuum moved by a finite unitary element is a multiple of a sum, over lattice
classes, of translates of the vacuum times roots of unity.
-/

/-!
## Values of `schrodingerOp` as admissible combinations

By finite Fourier inversion, the operator attached to a function modulo `𝔪` sends a vector to an
admissible combination of translates.
-/

end
end GRHReadable
end


