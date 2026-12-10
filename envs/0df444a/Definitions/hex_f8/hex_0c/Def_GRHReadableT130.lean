-- Prove2me | Definitions.hex_f8.hex_0c.Def_GRHReadableT130
-- name    : GRHReadableT130
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:39:36.694124+00:00
-- url     : https://prove2.me/theorems/f80c0626-653e-5345-96a8-721c2e3f3b97
-- title:
--   Definitions bundle GRHReadableT130 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 67 declarations of that development: 6 definitions, 6 instances and 55 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.besselBallVolume`, `GRHReadable.New.DiscreteSeries.besselPairHom`, `GRHReadable.New.SiegelWeil.transferPoint`, `GRHReadable.New.SiegelWeil.transferWeight`, `GRHReadable.New.normDensity`, `GRHReadable.New.realAdele`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.SiegelWeil.Formula.LagrangianZeroTerms`, `Lib.SiegelWeil.Formula.WeilRange`, `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Appendix.DiscreteSeries.GaussianShape`, `New.Appendix.DiscreteSeries.Periods`, `New.Appendix.DiscreteSeries.PositionGroup`, `New.Spanning.Bessel.Average`, `New.Spanning.Bessel.LargeFunction`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111` and `GRHReadableT112` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT148`, `GRHReadableT149` and `GRHReadableT151`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_0c.hex_18.Def_GRHReadableT111
import Definitions.hex_a9.hex_07.Def_GRHReadableT112

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay, tail bounds and the L² model of the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient. Norms of matrices are
operator norms on Euclidean space, and `a_g = New.blockDiagPart ε g` is the block diagonal part of
`g`. When `l` has gap `h`, Fischer's inequality gives `|c_λ(g)|² |det a_g|^h ≤ 1`, and the lower
bound `(‖g‖/2)² ≤ |det a_g|` turns this into polynomial decay of `c_λ`. The decay yields the
realisation of the module `U(𝔤)c_λ` in `L²(G)`. The file also gives explicit Lipschitz and tail
estimates for `l` with a big gap (`New.HCParam.HasLargeGap`) and entries bounded by `L`. Their
constants are polynomial in `L`.

## Main definitions and results

* `New.DiscreteSeries.norm_dsCoeff_le_pow`: if `l` has gap `h` (`New.HCParam.HasGap`) and `n` is
  nonempty, then |c_λ(g)| ≤ (2/‖g‖)^c for natural numbers c ≤ h.
* `New.HCParam.DsModule`, `New.HCParam.dsAction`, `New.HCParam.dsGenerator`: the module, its
  `gl n`-action by right derivatives, and its generator, which is `K`-highest by
  `New.isKHighest_dsGenerator`.
* `New.exists_smear_dsCoeffSmooth_eq`: every element of the module is an average
  ∫ α(y⁻¹) c_λ(g y) dy against a bump function α (a smearing of c_λ). This gives the decay bound
  `New.HCParam.HasLargeGap.exists_decay_bound`.
* `New.dsCoeff_schur_orthogonality`: Schur's product formula with the formal degree
  `New.HCParam.formalDegree`.
* `New.HCParam.HasLargeGap.toL2`: the embedding in `L²(G)`. The action is the derivative of right
  translation (`New.HCParam.HasLargeGap.isDerivedAction_toL2`), and each function is its own matrix
  coefficient against the generator
  (`New.HCParam.HasLargeGap.inner_toL2_dsGenerator_rightRegularL2`).
* `New.HCParam.HasLargeGap.isUnitaryCasimirGe`: the induced inner product is invariant, and the
  Casimir operator is at least `New.HCParam.casimirValue l`.

Notions from other files:
* `New.HCParam.IsKHighest`: a vector x of a gl_n-module is K-highest of weight ν if each E_aa acts
  on it by ν_a and the compact raising operators kill it.
* `New.HCParam.dsCoeff`: the function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to `n − 1` mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the Haar measure normalised by the compact dual.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` and `Lib.DiscreteSeries.CuspKernel` for sources.
-/

noncomputable section

/-! ## Right translation on L²(U(diag ε)) as a unitary representation -/

/-!
## The module U(𝔤)c_λ and its L² model

Conventions: `New.HCParam.HasLargeGap l A` is gap `500 n³ + A`; `K = U(diag ε) ∩ U(n)`; `casimirK 1`
(all signs equal) is the Casimir operator `Ω = ∑ E_ab E_ba` of `gl n`.
-/

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.Ring _root_.Real _root_.unitInterval _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.U _root_.GRHReadable.New.GlModule

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {B L : ℕ}

/-- For `l = 2λ` of gap `500 n³ + B` with all `|l a| ≤ L`, the right derivative of `c_λ` along a
matrix `X` is bounded by `(n + 1)⁴ (n + L + 1) ‖X‖` at every point of `U(diag ε)`. -/
theorem norm_rightDeriv_dsCoeffSmooth_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    (y : USign ε) (X : Matrix n n ℂ) :
    ‖(rightDeriv ε ℂ X l.dsCoeffSmooth).val y‖ ≤ (card n + 1) ^ 4 * (card n + L + 1) * ‖X‖ := by
  -- The derivative is the image under `X` of the highest vector `l.dsGenerator`, which has norm
  -- one. Values are bounded by norms, so the bound for the action of `X` applies.
  have action_le : ‖l.dsAction X l.dsGenerator‖ ≤
      (card n + 1) ^ 4 * (↑(L + card n) + 1 + (0 : ℕ)) * ‖X‖ * ‖l.dsGenerator‖ :=
    ((isKHighest_dsGenerator hg).norm_apply_le_of_mem_filtration hg.isUnitaryCasimirGe
      (abs_lowestKType_le hg hL) self_mem_filtration X).2
  refine (hg.norm_apply_le_norm (l.dsAction X l.dsGenerator) y).trans (action_le.trans_eq ?_)
  simp [hg.norm_dsGenerator, add_comm]

/-- For l = 2λ a parameter of gap 500n³+B with all |l_a| ≤ L, and x, g in U(diag ε):
|c_λ(xg) − c_λ(x)| ≤ 100(n+L+1)⁵‖g−1‖, in the operator norm. -/
theorem norm_dsCoeff_sub_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) (x g : USign ε) :
    ‖l.dsCoeff (x * g :) - l.dsCoeff x‖ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.val.val - 1‖ := by
  -- Join `1` to `g = 1 + A` by a curve `γ` in the group and bound the derivative along `x * γ t`.
  let A : Matrix n n ℂ := g.1.1 - 1
  by_cases! hA : 1 ≤ ‖A‖
  · -- Far from `1` the trivial bound `2` suffices.
    grw [norm_sub_le, norm_dsCoeff_le_one hg, norm_dsCoeff_le_one hg, ← hA]
    exact mod_cast by lia
  -- With `u t = 1 - ((t - 1) / 2) • A`, the curve is `1 + t • A * (u t)⁻¹` (the inverse of a
  -- non-unit is `0`), which stays in the group.
  let u (t : ℝ) : Matrix n n ℂ := 1 - ((t - 1) * 2⁻¹) • A
  let γ (t : ℝ) : USign ε := of IsHermitianInvolution.isUnit (1 + t • A * (u t)⁻¹ʳ)
    (conjTranspose_mul_signMatrix_mul_curve g t)
  have deriv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ D : ℂ,
      HasDerivAt (fun t ↦ l.dsCoeff (x * γ t :)) D t ∧ ‖D‖ ≤ 100 * (card n + L + 1) ^ 5 * ‖A‖ := by
    rintro t ⟨ht₀, ht₁⟩
    have small : ‖((t - 1) * 2⁻¹) • A‖ ≤ 2⁻¹ := by
      grw [norm_smul, hA, norm_eq_abs]
      grind
    -- `u t` is a unit `w` with `‖w⁻¹‖ ≤ 2`, by the geometric series.
    let w : (Matrix n n ℂ)ˣ := Units.oneSub _ (small.trans_lt two_inv_lt_one)
    have hγ : (γ t).1.1 = 1 + t • (A * w⁻¹) := by simp [γ, ← inverse_unit, u, w]
    have norm_inv_le : ‖w⁻¹.1‖ ≤ 2 := by
      refine (tsum_geometric_le_of_norm_lt_one _ (by grind)).trans ?_
      grw [small]
      bound
    -- The derivative of `γ` at `t`, from that of the inverse at the unit `w`.
    let γ' : Matrix n n ℂ := t • (2 : ℝ)⁻¹ • (A * (w⁻¹ * (A * w⁻¹))) + A * w⁻¹
    have hγ' : HasDerivAt (fun t ↦ (x * γ t).1.1) (x * γ') t := by
      have hw : u t = w.1 := by simp [u, w]
      have h_u : HasDerivAt u (-((2 : ℝ)⁻¹ • A)) t := by
        simpa [u] using ((((hasDerivAt_id t).sub_const 1).mul_const 2⁻¹).smul_const A).const_sub 1
      have h_inv : HasDerivAt (fun s ↦ (u s)⁻¹ʳ) ((2 : ℝ)⁻¹ • (w⁻¹.1 * (A * w⁻¹.1))) t := by
        simpa [Function.comp_def, mul_assoc] using
          (hasFDerivAt_ringInverse (𝕜 := ℝ) w).comp_hasDerivAt_of_eq t h_u hw.symm
      simpa [γ, γ', hw, mul_add, mul_assoc, smul_comm t (2 : ℝ)⁻¹, add_comm] using
        ((((hasDerivAt_id t).smul_const A).mul h_inv).const_add 1).const_mul x.1.1
    have norm_γ : ‖(γ t).1.1‖ ≤ 3 := by
      grw [hγ, norm_add_le, norm_smul, norm_mul_le, norm_inv_le, hA, norm_of_nonneg ht₀, ht₁]
      norm_num
    have norm_γ' : ‖γ'‖ ≤ 4 * ‖A‖ := by
      grw [norm_add_le, norm_smul, norm_smul, norm_mul_le, norm_mul_le, norm_mul_le, norm_inv_le,
        norm_inv_le, norm_of_nonneg ht₀, ht₁]
      norm_num
      nlinarith [norm_nonneg A]
    have direction : x * γ' = (x * γ t).1 * ((γ t)⁻¹.1.1 * γ') := by simp [mul_assoc]
    refine ⟨_, hasDerivAt_curve l.dsCoeffSmooth (hγ'.congr_deriv direction), ?_⟩
    calc _ ≤ (card n + 1) ^ 4 * (card n + L + 1) * ‖(γ t)⁻¹.1.1 * γ'‖ :=
           norm_rightDeriv_dsCoeffSmooth_le hL ..
      _ ≤ (card n + L + 1) ^ 4 * (card n + L + 1) * (3 * (4 * ‖A‖)) := by
        grw [norm_mul_le, U.norm_inv, norm_γ, norm_γ']
        gcongr
        simp
      _ = 12 * (card n + L + 1) ^ 5 * ‖A‖ := by ring
      _ ≤ 100 * (card n + L + 1) ^ 5 * ‖A‖ := by gcongr; norm_num
  -- The mean value inequality on `[0, 1]`, with `γ 0 = 1` and `γ 1 = g`.
  choose! D hD D_le using deriv_le
  simpa [γ, u, A] using (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hD t ht).hasDerivWithinAt) D_le zero_mem one_mem

/-- Let `l` have gap 500n³+B, all |l_a| ≤ L, and β ≥ n + L + 1, where n = card n. If g in
`New.USign ε` satisfies ‖g − 1‖ ≤ (200 β⁵)⁻¹ in the operator norm, then ‖c_λ(g)‖ ≥ 1/2. -/
theorem half_le_norm_dsCoeff [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) {β : ℝ}
    (hβ : card n + L + 1 ≤ β) {g : USign ε} (hg_near : ‖g.val.val - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    2⁻¹ ≤ ‖l.dsCoeff g‖ := by
  have β_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  -- `l.dsCoeff g` is within `1 / 2` of `l.dsCoeff 1 = 1`.
  have close : ‖l.dsCoeff g - 1‖ ≤ 2⁻¹ :=
    calc _ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.1.1 - 1‖ := by simpa using norm_dsCoeff_sub_le hL 1 g
      _ ≤ 100 * β ^ 5 * (200 * β ^ 5)⁻¹ := by grw [hg_near, hβ]
      _ = 2⁻¹ := by field
  grind [abs_norm_sub_norm_le (l.dsCoeff g) 1, norm_one]

/-- Let `l` have gap `500 n³ + B` and all `|l a| ≤ L`. Let `j` be a homomorphism from a group `S`
to `USign ε` and `ν` a right invariant measure on `S` for which `l.dsCoeff ∘ j` is square
integrable. For `r ≥ 1` the set of `s` with `‖j s‖ ≤ r` has measure at most
`(2000 * ℓ ^ 6 * r ^ 2) ^ (2 * card n ^ 2)` times `∫ 4 * ‖l.dsCoeff (j s)‖ ^ 2`, where
`ℓ = card n + L + 1`. -/
theorem measure_ball_le_integral_dsCoeff [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    {S : Type} [Group S] [MeasurableSpace S] [MeasurableMul S] (ν : Measure S)
    [ν.IsMulRightInvariant] (j : S →* USign ε)
    (h_int : Integrable (fun s : S ↦ ‖l.dsCoeff (j s)‖ ^ 2) ν) (r : ℝ) (hr : r ≥ 1) :
    ν {s : S | ‖(j s).val.val‖ ≤ r} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * r ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖l.dsCoeff (j s)‖ ^ 2 ∂ν) := by
  let δ : ℝ := (200 * (card n + L + 1) ^ 5)⁻¹
  -- On the ball of radius `δ` around `1` we have `1 ≤ 4 * ‖l.dsCoeff (j s)‖ ^ 2`.
  have small_ball : ν {s | ‖(j s).1.1 - 1‖ ≤ δ} ≤ .ofReal (∫ s, 4 * ‖l.dsCoeff (j s)‖ ^ 2 ∂ν) := by
    refine (h_int.const_mul 4).measure_le_integral (.of_forall (by simp)) fun s hs ↦ ?_
    grw [← half_le_norm_dsCoeff hL le_rfl hs]
    norm_num
  -- The covering bound `measure_ball_le_covering` compares the two balls, with the factor
  -- `K ^ (2 * card n ^ 2)` for any `K ≥ 3 * δ⁻¹ * r ^ 2`.
  have const_le :
      3 * (200 * (card n + L + 1) ^ 5) * r ^ 2 ≤ 2000 * (card n + L + 1) ^ 6 * r ^ 2 := by
    rw [← mul_assoc]
    gcongr <;> norm_num [add_nonneg, le_add_iff_nonneg_left]
  grw [← small_ball]
  simpa [δ] using measure_ball_le_covering ν j 1 (by bound) hr const_le

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- On Hom(V,T), the zero term for the splitting with k and l exchanged, that is along the maps
killing l^⊥, is the integral over adelic x, in rational coordinates, of the terms of the mixed model
(the terms f[x_T⁻¹x], by `New.Space.Splitting.homSlice_eq_slice`). -/
lemma symm_homSource_zeroTerm_eq_integral (f : 𝒮 (V.hom T)) :
    (D.symm.homSource T).zeroTerm f = ∫ x : n' × p → 𝔸 E, (D.homSource T).slice x f := by
  -- Replace the zero term by that of `H.symm`; it is a mean over the quotient by the rational
  -- vectors, which unfolds into the integral of the mixed model.
  set H : (V.hom T).Splitting (V₀.hom T) (n' × p) := D.homSource T
  -- Both splittings have the same `i`, and their frames `k` are orthogonal, as `l` is isotropic.
  have h_zeroTerm_symm : (D.symm.homSource T).zeroTerm = H.symm.zeroTerm := by
    apply H.symm.zeroTerm_congr
    · simp [symm, homSource, H, gram_ll, conjTranspose_kronecker, conjTranspose_J, hom_J,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
    · simp [symm, homSource, H]
  ext y
  -- At each `x`, the values of the terms `f[ξ + x]` at `y` sum over rational `ξ` to the value of
  -- `f` at `ι y + l x`: the expansion `hasSum_theta_slice` of θ at the translate of `f`.
  have h_sum (x : n' × p → 𝔸 E) :
      HasSum (fun ξ : New.ratVectors E (n' × p) ↦ H.slice (ξ +ᵥ x) f y)
        (f (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x)) := by
    refine (Equiv.ofInjective _ (toAdele (E := E)).injective.comp_left).hasSum_iff.mp ?_
    -- After reindexing, the index is a rational vector ξ, which acts by adding `toAdele ∘ ξ`.
    show HasSum (fun ξ : n' × p → E ↦ H.slice (toAdele ∘ ξ + x) f y) _
    simpa [mulVec_add] using
      H.hasSum_theta_slice ((V.hom T).ϱ (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x) f)
  -- Evaluation at `y` is the continuous linear map `evalAt`, so it commutes with the integral.
  let evalAt := (V₀.hom T).rawTheta ∘L (V₀.hom T).ϱ y
  have h_int := H.integrable_slice f
  -- Unfold the mean over the quotient by the rational vectors, which has volume one.
  have h_unfold :
      quotMean (New.ratVectors E (n' × p)) (fun x ↦ f (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x)) =
        ∫ x, evalAt (H.slice x f) := by
    simpa [symm, kAdelic, lAdelic, iAdelic] using
      quotMean_tsum_eq_integral _ _ (evalAt.integrable_comp h_int)
        (H.symm.isContPeriodic_along_k f y) h_sum
  rw [h_zeroTerm_symm, zeroTerm_apply]
  exact h_unfold.trans (evalAt.integral_comp_comm h_int)

/-! ### The Levi and radical laws -/

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-! ### A maximum principle -/

/-- Maximum principle. Let v be a real function bounded above, let finitely many a_i satisfy
∑|a_i| < l, and let l·v(g) ≤ ∑|a_i| v(r(g,i)) for all g. Then v ≤ 0. -/
lemma SiegelWeil.maximum_principle {G ι : Type*} [Fintype ι] {v : G → ℝ}
    (hv_bdd : BddAbove (Set.range v)) {l : ℝ} (a : ι → ℂ) (r : G → ι → G)
    (h_sum_lt : ∑ i : ι, ‖a i‖ < l) (h_le : ∀ g : G, l * v g ≤ ∑ i : ι, ‖a i‖ * v (r g i))
    (g : G) : v g ≤ 0 := by
  -- Taking the supremum over `g` gives `l * sup v ≤ (∑ i, ‖a i‖) * sup v`, so `sup v ≤ 0`.
  have : Nonempty G := ⟨g⟩
  have hl_nonneg : 0 ≤ l := le_trans (by positivity) h_sum_lt.le
  have h_sup : l * ⨆ g, v g ≤ (∑ i, ‖a i‖) * ⨆ g, v g := by
    rw [Real.mul_iSup_of_nonneg hl_nonneg]
    refine ciSup_le fun g ↦ ?_
    grw [h_le g, le_ciSup hv_bdd, ← sum_mul]
  nlinarith [le_ciSup hv_bdd g]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.LagrangianZeroTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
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

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`New.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `New.Core.numInfPlaces E` is the number of infinite places.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Core _root_.Real _root_.ContinuousLinearMap _root_.GRHReadable.New.G _root_.Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

variable (T P)

/-- The idele norm is bounded on the ideles that lie in a compact set `C` of adeles. -/
lemma exists_ideleAbs_le_of_isCompact {F : Type} [Field F] [CMType F] [WeilData F] {C : Set (𝔸 F)}
    (hC : IsCompact C) : ∃ R : ℝ, ∀ d : (𝔸 F)ˣ, d.val ∈ C → ideleAbs d ≤ R := by
  -- The ideles in `C` of norm at least `1`, read as `1 × 1` matrices, form a compact set.
  have h_compact : IsCompact {A : GL (Fin 1) (𝔸 F) |
      A.val ∈ (fun d : 𝔸 F ↦ !![d]) '' C ∧ 1 ≤ ideleAbs A.det} :=
    isCompact_setOf_le_ideleAbs_det (hC.image_of_continuous _) one_pos
  obtain ⟨R, hR⟩ := (h_compact.image_of_continuous fun A ↦ ideleAbs A.det).bddAbove
  refine ⟨max R 1, fun d hd ↦ (le_total (ideleAbs d) 1).elim le_max_of_le_right fun h_ge ↦ ?_⟩
  have h_det : (GeneralLinearGroup.scalar (Fin 1) d).det = d := Units.ext (by simp)
  rw [← h_det] at h_ge ⊢
  exact le_max_of_le_left (hR ⟨.scalar (Fin 1) d, ⟨⟨d, hd, by simp [← ext_iff]⟩, h_ge⟩, rfl⟩)

end New.SiegelWeil

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`New.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`New.SiegelWeil.maximum_principle` applies.
-/

section CuspidalVanishing

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.New _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.G _root_.Complex

/-- For a real `x > 1` and positive `p`, `k`, write `q = x * x`. The product of
`∏ j < k, (1 + q ^ j * x ^ (2 * p))` and `∏ j < 2 * p, (1 + q ^ j * x ^ k)` is less than
`∏ j < 2 * p + k, (1 + q ^ j)`. The first product consists of the middle `k` factors of the last. -/
lemma New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow {x : ℝ} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- The outer factors are compared in pairs, whose exponents have the same sums; the difference of
  -- the two sides of `pair` is `x ^ (2j) (x ^ k - 1) (x ^ (2p + k) - 1)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    linear_combination x ^ (2 * j) *
      mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne') (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  -- Group the outer factors in pairs and set the middle `k` factors aside.
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

section SplitPlace

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {w : FinPlace E}

/-- The weight of the subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` that the Hecke transfer
at `-1` gives on the side of `S`, for `S` of rank `2 * p` and `T` of rank `N = 2 * p + k`. Here
`𝔽_w = ResField w` is the residue field, `w.q` is the norm of `w` and `υ.atUniformizer w` the value
of the splitting character at a uniformiser. For `x ≥ 0`, `qPochhammer q k (-x)` has norm
`∏ j < k, (1 + q ^ j * x)`, and `heckePolyCoeff y U = (-y) ^ dim U * q ^ (dim U choose 2)`. -/
def New.SiegelWeil.transferWeight (p k N : ℕ) (U : Submodule (ResField w) (n → ResField w)) : ℂ :=
  qPochhammer w.q k (-√w.q ^ (2 * p)) *
    heckePolyCoeff (-(w.q ^ k * √w.q ^ (2 * p) / ((υ.atUniformizer w ^ N)⁻¹ * √w.q ^ N))) U

/-- The point of the unitary group `G E s`, supported above the split place `w` (the inverse of the
representative `basicCosetRep U` of `U`, put at `w` by `ofSplitPlace`), by which the summand of the
subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` translates. -/
def New.SiegelWeil.transferPoint (s : n → ℤˣ) (hw : w.IsSplit)
    (U : Submodule (ResField w) (n → ResField w)) : G E s :=
  (1, ofSplitPlace hw (basicCosetRep U)⁻¹)

/-- For `x ≥ 0`, the norm of `qPochhammer q k (-x)` is `∏ j < k, (1 + q ^ j * x)`. -/
lemma New.SiegelWeil.norm_qPochhammer_neg (q k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖qPochhammer q k (-x)‖ = ∏ j ∈ range k, (1 + (q : ℝ) ^ j * x) := by
  rw [← Real.norm_of_nonneg (prod_nonneg fun j _ ↦ by positivity), ← norm_real]
  simp

omit [Fintype n] [DecidableEq n] in
/-- The norm of the weight of `U` for `N = 2 * p + k`: with `x = √q`, `q = w.q` the norm of `w`, it
is `∏ j < k, (1 + q ^ j * x ^ (2 * p))` times `(x ^ k) ^ dim U * q ^ (dim U choose 2)`. -/
lemma New.SiegelWeil.norm_transferWeight (p k : ℕ) (U : Submodule (ResField w) (n → ResField w)) :
    ‖transferWeight p k (2 * p + k) U‖ =
      (∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p))) *
        ((√w.q ^ k) ^ Module.finrank (ResField w) U *
          (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2) := by
  have h_hecke : ‖qPochhammer w.q k (-√w.q ^ (2 * p))‖ =
      ∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p)) := by
    simpa using norm_qPochhammer_neg w.q k (x := √w.q ^ (2 * p)) (by positivity)
  have hq_pos : 0 < √(w.q : ℝ) := zero_lt_one.trans (by simp [lt_sqrt])
  have h_ratio : (w.q : ℝ) ^ k * √w.q ^ (2 * p) / √w.q ^ (2 * p + k) = √w.q ^ k := by
    nth_rw 1 [← Real.mul_self_sqrt w.q.cast_nonneg]
    field_simp
    ring
  rw [transferWeight, norm_mul, h_hecke, ← h_ratio]
  simp [heckePolyCoeff, card_ResField, abs_of_pos hq_pos,
    show ‖υ.atUniformizer w‖ = 1 from Circle.norm_coe _]

omit [DecidableEq n] in
/-- If `card n = 2 * p`, `p` and `k` are positive and `N = 2 * p + k`, the total weight
`∑ U, ‖transferWeight p k N U‖` is less than `‖qPochhammer w.q N (-1)‖ = ∏ l < N, (1 + q ^ l)`,
where `q = w.q` is the norm of the place `w`. -/
lemma New.SiegelWeil.sum_norm_transferWeight_lt {p k N : ℕ} (hn : Fintype.card n = 2 * p)
    (hN : N = 2 * p + k) (hp : 0 < p) (hk : 0 < k) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k N U‖ <
      ‖qPochhammer w.q N (-1)‖ := by
  -- The total weight is a product, by the `q`-binomial theorem, and so is the right side.
  -- With `x = √q` this is `prod_mul_prod_lt_prod_one_add_pow`.
  have binomial : ∑ U : Submodule (ResField w) (n → ResField w),
      (√w.q ^ k) ^ Module.finrank (ResField w) U *
        (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2 =
      ∏ j ∈ range (2 * p), (1 + (w.q : ℝ) ^ j * √w.q ^ k) := by
    simpa [← Complex.ofReal_inj, heckePolyCoeff, hn, card_ResField] using
      q_binomial_submodule n (ResField w) ⊤ (-√w.q ^ k)
  have h_right : ‖qPochhammer w.q (2 * p + k) (-1)‖ =
      ∏ j ∈ range (2 * p + k), (1 + (w.q : ℝ) ^ j) := by
    simpa using norm_qPochhammer_neg w.q (2 * p + k) zero_le_one
  have hq : 1 < √(w.q : ℝ) := by simp [lt_sqrt]
  simp only [hN, norm_transferWeight, ← mul_sum, binomial, h_right]
  simpa only [Real.mul_self_sqrt w.q.cast_nonneg] using prod_mul_prod_lt_prod_one_add_pow hq hp hk

/-- Let `D` split `V` over a space `V₀` of rank zero, let `A` be a set of finite places disjoint
from its conjugate, `g` in the group of `V` and `f` in `𝒮 V`. As `Ψ` runs over the nonnegative
Schwartz–Bruhat functions above `A`, the zero terms of `V.ω g (V.schrodingerOp A Ψ f)` are
nonnegative real multiples of one vector `v`. Here `V.ω` is the Weil representation, and
`V.schrodingerOp A Ψ` is the combination of Heisenberg operators on `𝒮 V` whose counterpart in the
Schrödinger model is `Ψ`. -/
lemma New.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul {n₀ q : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] [Fintype q] [DecidableEq q] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ q) {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (g : G E s) (f : 𝒮 V) :
    ∃ v : 𝒮 V₀, ∀ (Ψ : (n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ], 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ D.zeroTerm (V.ω g (V.schrodingerOp A Ψ f)) = (r : ℂ) • v := by
  -- Write `g = g₀ h` with `g₀` adapted to `D`. The element `h` moves `Ψ` and replaces `f` by a
  -- vector `u` independent of `Ψ`; the zero term after `g₀` integrates the moved function.
  obtain ⟨g₀, hg₀, -⟩ := D.exists_isAdapted_and_frame_eq 1
  obtain ⟨h, rfl⟩ : ∃ h : G E s, g₀ * h = g := ⟨_, mul_inv_cancel_left g₀ g⟩
  let u : 𝒮 V := V.ω h (V.schrodingerOp A (fun x : n → 𝔸f E ↦ boxIndicator n A (h.2 *ᵥ x)) f)
  refine ⟨V₀.schrodingerOp A 1 (D.zeroTerm (V.ω g₀ (V.projOn A u))), fun Ψ _ hΨ ↦ ?_⟩
  let Φ (x : n → 𝔸f E) : ℂ := Ψ (↑h.2⁻¹ *ᵥ x)
  have h_zero : D.zeroTerm (V.ω g₀ (V.schrodingerOp A Φ u)) =
      V₀.schrodingerOp A (D.sliceDatum A g₀ 1 Φ 0) (D.zeroTerm (V.ω g₀ (V.projOn A u))) := by
    simpa [slice_zero] using
      hg₀.omega_schrodingerOp_of_isMixedLaw isMixedLaw_slice 0 u hA (IsSchwartzBruhat.comp_mulVec _)
  -- The function `sliceDatum` lives on a point, and its value is the integral of `Φ ≥ 0`.
  let I : ℂ := D.sliceDatum A g₀ 1 Φ 0 0
  have hI : 0 ≤ I := MeasureTheory.integral_nonneg fun b ↦ by simpa using hΨ _
  have h_slice : D.sliceDatum A g₀ 1 Φ 0 = (‖I‖ : ℂ) • (1 : (n₀ → 𝔸f E) → ℂ) := by
    funext y
    simp [Subsingleton.elim y 0, ← eq_coe_norm_of_nonneg hI, I]
  refine ⟨‖I‖, norm_nonneg I, ?_⟩
  rw [← rep_apply_apply, (V.omega_schrodingerOp hA h f).2, h_zero, h_slice, map_smul,
    _root_.smul_apply]

end SplitPlace

end CuspidalVanishing

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.WeilRange
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New end GRHReadable.New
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

attribute [local simp] _root_.GRHReadable.New.SiegelWeil.radicalElement_eq_conj_levi
/-- Let `exps : ι → p → ℕ` give a vector of exponents for each index, let `d ≠ 0` and `C ≠ ∞`, and
suppose that, for every vector `x`, at most `C * (2 ^ d) ^ (∑ i, ∑ j, (x i + x j)) * N` indices have
exponents `x`. Then the sum over the indices `L` of `A / ((2 ^ d) ^ ∑ i, exps L i) ^ k` is finite
if `2 * card p < k`. -/
lemma tsum_div_two_pow_lt_top {ι : Type*} {exps : ι → p → ℕ} {d k N : ℕ} {C : ℝ≥0∞} (A : NNReal)
    (hd : d ≠ 0) (hk : 2 * Fintype.card p < k) (hC : C ≠ ∞)
    (fibre_le : ∀ x : p → ℕ,
      ((exps ⁻¹' {x}).encard : ℝ≥0∞) ≤
        C * ENNReal.ofReal ((2 ^ d) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * N) :
    ∑' L : ι, (A / ((2 ^ d) ^ ∑ i : p, exps L i) ^ k : ℝ≥0∞) < ∞ := by
  -- Sum over the fibres of `exps`: a product of geometric series of ratio `ratio < 1`.
  let ratio : ℝ≥0∞ := .ofReal (2 ^ (2 * card p) / 2 ^ k) ^ d
  have summand_eq (x : p → ℕ) :
      C * ENNReal.ofReal ((2 ^ d) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * N *
          (A / ((2 ^ d) ^ ∑ i : p, x i) ^ k) =
        C * N * A * ∏ i : p, ratio ^ x i := by
    simp [ratio, toNat_add, division_def, prod_pow_eq_pow_sum, ← mul_sum, ENNReal.inv_pow,
      sum_add_distrib, mul_assoc]
    ring
  calc ∑' L : ι, (A / ((2 ^ d) ^ ∑ i : p, exps L i) ^ k : ℝ≥0∞)
    _ = ∑' x : p → ℕ, ((exps ⁻¹' {x}).encard : ℝ≥0∞) * (A / ((2 ^ d) ^ ∑ i : p, x i) ^ k) := by
      rw [← tsum_fiberwise _ exps]
      exact tsum_congr fun x ↦ by rw [tsum_congr fun L ↦ by rw [L.prop], tsum_set_const]
    _ ≤ ∑' x : p → ℕ, C * N * A * ∏ i : p, ratio ^ x i := by
      grw [fibre_le, tsum_congr summand_eq]
    _ ≤ C * N * A * ∏ _i : p, ∑' a : ℕ, ratio ^ a := by
      grw [ENNReal.tsum_mul_left, tsum_prod_le_prod_tsum]
    _ < ∞ := by
      simp [ratio, mul_lt_top_iff, hC.lt_top, div_lt_one, pow_lt_one_iff, pow_lt_pow_right₀, hk, hd]

omit [WeilData E] in
/-- Let `δ` be a rational point of the unitary group of `S`. No column of `δ k` vanishes, where `k`
is the isotropic frame of the complete splitting `P`. -/
lemma exists_mul_k_apply_ne_zero (δ : U S.J) (j : p) :
    ∃ i : n, (δ.val.val * P.k) i j ≠ 0 := by
  by_contra! h_col
  have h_pair : (δ.val.val * P.l)ᴴ * S.J * (δ.val.val * P.k) = 1 :=
    (U.gram_invariant ..).trans P.gram_lk
  -- The diagonal entry `j` of this pairing would be zero.
  simpa [Matrix.mul_apply, h_col] using congrFun₂ h_pair j j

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

section SiegelWeilFormula

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Filter _root_.Fintype _root_.GRHReadable.New _root_.Core _root_.GRHReadable.New.Core _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Metric _root_.Subsingleton _root_.Set.Subsingleton _root_.Filter.Subsingleton

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : Space E n s} (T : Space E m t) (P : SiegelWeil.CompleteSplitting S p)

omit [WeilData E] in
/-- Let `P` be a complete splitting of `S` with frame `k` and let `D₁` split off the line spanned by
the column `ι` of `k`. The Levi element of `diag (2 ^ x i)` scales the row `D₁.lCoord` by the
conjugate of `2 ^ (-x ι)` (at the infinite places; `twoAtInfinity E` is `2` there and `1` at the
finite places; `adeleMatrix` is the matrix of a group element in standard coordinates). The row
`D₁.lCoord` gives the `l`-coordinate of an adelic vector in `D₁`. -/
lemma New.SiegelWeil.lCoord_mul_levi_dyadicDiag {n₁ : Type} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) (x : p → ℕ) :
    D₁.lCoord * (P.levi (dyadicDiag (x ·), 1)).adeleMatrix =
      star (twoAtInfinity E ^ x ι)⁻¹.val • D₁.lCoord := by
  have h_row : P.lCoord * (P.levi (dyadicDiag (x ·), 1)).adeleMatrix =
      ((dyadicDiag (x ·) : GL p (𝔸 E))⁻¹.val)ᴴ * P.lCoord :=
    P.lCoord_mul_adeleMatrix (P.actsOnFrame_levi (dyadicDiag (x ·)) 1)
  ext1
  -- Entry `ι` of the row identity for `P`.
  simpa [dyadicDiag, ← map_inv, lCoord, kAdelic, hk] using! congrFun₂ h_row ι _

end SiegelWeilFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.SiegelClassSum
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses

This file derives Siegel's formula for representation numbers from the Siegel–Weil formula
`New.SiegelWeil.siegel_weil`. It applies that formula to the hyperbolic plane and to the positive
definite space `stdSpace E κ` with form x*x, of rank at least 3. Laplace's integral for 1/Γ supplies
the archimedean factor.

## Main definitions and results

* `New.SiegelWeil.siegel_weil_one_vector`: the mean of `∑_ξ Ψ(h⁻¹ ξ)` is `Ψ(0)` plus the sum over
  β in E⁺ of the integrals `∫ Ψ(x) ψ(β x* x / 2) dx`.
* `New.SiegelWeil.siegel_weil_fourierCoeff`: the part of this formula that counts the vectors of
  one norm α ≠ 0, detected by a phase.
* `New.normDensity`: the density at α of a function Φ₀ of finite adelic vectors, a Fourier integral
  over the self-adjoint finite adeles.
* `New.classSum_eq_mul_normDensity`: for totally positive α, the class sum (`New.classSum`) of the
  numbers of representations of α by x*x, weighted by Φ₀, is the class sum of 1 times |D_E|^(1/4),
  the factors at the infinite places and the density of Φ₀ at α.
* One step of the mass formula, with an error term: `New.abs_log_mass_ratio_sub_le` estimates the
  ratio of the masses `New.mass E (j + 1)` and `New.mass E j` of the genera of standard lattices. It
  applies Siegel's formula `New.classSum_eq_mul_normDensity` to the vectors of norm `1` in the
  standard lattice, whose class sum is `New.mass E j` by `New.classSum_card_norm_one_eq_mass`, and
  bounds the density by a Gauss sum estimate.

Notions from other files:
* `New.SiegelWeil.mixedValue`: the slice f[x], the value of a test function f at a point x in the
  Schrödinger model. The function x ↦ f[x] is called the Schrödinger function of f.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the functional ev_L attached to a Lagrangian L, the value
  at 0 in a Schrödinger model along L.
* `New.classSum`: the sum of a function over the classes of a level, weighted by 1/#Aut.
* `New.mass`: the mass of the genus of O_E^l, the sum of 1/#Aut over its classes.

## Relation to the literature

Known result: Siegel's formula for representing a number by a hermitian form. Here it is stated for
the representations of a totally positive number by a sum of at least three norms over a CM field
with enough roots of unity, a splitting character and a self-dual lattice, at any level and for any
nonnegative invariant test function. The singular series is left as one adelic Fourier integral, and
the formula is read off from the Siegel–Weil formula. The local densities are not evaluated: for the
standard lattice the integral is estimated by Gauss sums and a zeta value. Source: A. Weil, Acta
Math. 113 (1965), Thm 5 for one vector; classically, C. L. Siegel, Ann. of Math. 36 (1935), and
H. Braun, Zur Theorie der hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

Known result: Mass formula for unimodular hermitian lattices, as the ratio of consecutive masses.
Only this ratio in large rank is obtained, up to an explicit error that depends on the field only
through its degree, for CM fields with enough roots of unity (so unramified over the real subfield),
a splitting character and a self-dual rank-one lattice. It is derived from Siegel's formula for
vectors of norm one and a Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass
formula of Shimura, Duke Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms
with small class number (2016), 4.2.7, 4.2.9.
-/

section OneVector

open _root_.NumberField _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Int _root_.Finset.Int _root_.GRHReadable.AddChar _root_.AddChar _root_.GaussianFourier _root_.FractionalIdeal _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.Fintype _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.FourierTransform

/-! ### The Siegel–Weil formula for the hyperbolic plane -/

/-! ### The vectors of one norm, detected by a phase -/

/-- With `R = E⁺` the maximal real subfield of `E`, let `ι` be the diagonal map from `R` to the
product of the real functions on the places and the self-adjoint finite adeles (`Φ v` is the
embedding at the place `v`). Then there is a bounded measurable `Ω` of volume `|D_E|^(-1/4)` such
that every point has exactly one translate by `R` in `Ω ×ˢ selfAdjointCodifferent E 1`, where
`selfAdjointCodifferent E 1` is the group of self-adjoint finite adeles in the inverse different. -/
lemma New.exists_fundamentalDomain_real {E : Type} [Field E] [CMType E] [WeilData E]
    (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
    (ι_fst : ∀ (a : maximalRealSubfield E) (v : InfinitePlace E), (ι a).1 v = (Φ v a).re)
    (ι_snd : ∀ a : maximalRealSubfield E, ((ι a).2 : 𝔸f E) = (a : E)) :
    ∃ Ω : Set (InfinitePlace E → ℝ),
      MeasurableSet Ω ∧
      Bornology.IsBounded Ω ∧
      √√|NumberField.discr E| * volume.real Ω = 1 ∧
      ∀ x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E),
        ∃! a : maximalRealSubfield E, ι a + x ∈ Ω ×ˢ selfAdjointCodifferent E 1 := by
  let R : Subfield E := maximalRealSubfield E
  -- `selfAdjointCodifferent E 1` meets `R` in its inverse different `J`: as `E / R` is unramified,
  -- the different of `E` is the extension of that of `R`.
  let J : (FractionalIdeal (nonZeroDivisors (𝓞 R)) R)ˣ :=
    .mk0 (differentIdeal ℤ (𝓞 R))⁻¹ (by simp [differentIdeal_ne_bot])
  have h_meet (a : R) : (ι a).2 ∈ selfAdjointCodifferent E 1 ↔ a ∈ J.val := by
    -- Both sides say that `d a` is integral, for `d` in the different of `E`, resp. of `R`.
    suffices (∀ d ∈ Ideal.map (algebraMap (𝓞 R) (𝓞 E)) (differentIdeal ℤ (𝓞 R)),
        ((d : E) : 𝔸f E) * (a : E) ∈ Ô E) ↔
        ∀ d ∈ differentIdeal ℤ (𝓞 R), (((d : R) : E) : 𝔸f E) * (a : E) ∈ Ô E by
      simp [J, mem_inv_iff, ← algebraMap_mem_Ô, forall_ψf_mul_eq_one_iff, mul_comm a,
        ← IsIntegralClosure.isIntegral_iff (R := ℤ),
        ← isIntegral_algebraMap_iff (A := R) (B := E) (algebraMap R E).injective, R, mul_comm (ι a).2.val,
          selfAdjointCodifferent,
        differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 R) (𝓞 E), differentIdeal_ne_bot]
      rwa [ι_snd]
    -- The condition is linear, so it may be checked on generators of the extended ideal.
    let M : Ideal (𝓞 E) := (Subalgebra.toSubmodule ⟨_, coe_mem_Ô (E := E)⟩).comap
      (.toSpanSingleton (𝓞 E) (𝔸f E) ((a : E) : 𝔸f E))
    exact Ideal.map_le_iff_le_comap (K := M)
  -- `R + selfAdjointCodifferent E 1` is everything: with `c = stdLattice.traceOneAdele`, if
  -- `c z - a` is integral, then so is `z - (a + star a)`, because `c + star c = 1`.
  have h_span (z : selfAdjoint (𝔸f E)) : ∃ a : R, z - (ι a).2 ∈ selfAdjointCodifferent E 1 := by
    obtain ⟨a, ha⟩ := exists_sub_mem_Ô (stdLattice.traceOneAdele * z.val)
    refine ⟨Algebra.trace R E a, fun x hx ↦ ψf_eq_one_of_mem (mul_mem ?_ hx)⟩
    simpa [← add_mul, ← map_add, sub_add_sub_comm, ← trace_maximalRealSubfield_eq_add_star, ι_snd,
      R,
      z.2.star_eq] using add_mem ha (star_mem_Ô ha)
  obtain ⟨e, he, h_re⟩ := exists_mixedEquiv_maximalRealSubfield (E := E)
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ :=
    exists_fundDomain_prod ι (selfAdjointCodifferent E 1) J h_meet
    h_span e he fun a ↦ (h_re a).trans (funext fun v ↦ (ι_fst a v).symm)
  refine ⟨Ω, hΩ, h_bdd, ?_, h_unique⟩
  -- The volume of `Ω` is `N(J) √|D_R| = |D_R|^{-1/2}`, and `|D_E| = D_R²`.
  simp [h_vol, J, Int.norm_eq_abs, ← cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq, field, R,
    sqrt_sq_eq_abs,
    coeIdeal_absNorm, absNorm_differentIdeal R, measureReal_def, discr_ne_zero]

/-- An adele of the real subfield `E⁺`, given by its real components and its finite part, as a
self-adjoint adele of `E`. -/
noncomputable def New.realAdele {E : Type} [Field E] [CMType E]
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : 𝔸 E :=
  (fun v ↦ z.1 v, z.2)

open scoped _root_.Classical in
/-- There are an injective additive map `ι` from `E⁺` to pairs of real components and self-adjoint
finite adeles, compatible with the diagonal embedding through `realAdele`, and a bounded set `Ω` of
real components such that `Ω ×ˢ selfAdjointCodifferent E 1` (the second factor is the inverse
different) is a fundamental domain for the image of `ι`. For self-adjoint `β`, the integral over it
of `z ↦ ψ(z β / 2)`, times `|D_E|^(1/4)`, is `1` if `β = 0` and `0` otherwise. -/
lemma New.exists_isAddFundamentalDomain_realAdele (E : Type) [Field E] [CMType E] [WeilData E] :
    ∃ (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
      (Ω : Set (InfinitePlace E → ℝ)),
      Injective ι ∧
      (∀ (a : maximalRealSubfield E) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)),
        realAdele (ι a + z) = toAdele (a : E) + realAdele z) ∧
      Bornology.IsBounded Ω ∧
      IsAddFundamentalDomain ι.range (Ω ×ˢ selfAdjointCodifferent E 1) (volume.prod volume) ∧
      ∀ β : E, star β = β → (√√|discr E| : ℂ) * ∫ z in Ω ×ˢ selfAdjointCodifferent E 1,
        (stdAddChar E ((2⁻¹ : E) * (realAdele z * β)) : ℂ) ∂volume.prod volume =
        if β = 0 then 1 else 0 := by
  -- `r` passes from the self-adjoint adeles of `E` to pairs.
  let R : Subfield E := maximalRealSubfield E
  let r (x : selfAdjoint (𝔸 E)) : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) :=
    (fun v ↦ ((x : 𝔸 E).1 v).re, ⟨(x : 𝔸 E).2, congrArg Prod.snd x.2.star_eq⟩)
  have realAdele_add (x : selfAdjoint (𝔸 E))
      (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      realAdele (r x + z) = x + realAdele z := by
    ext v
    · simp [realAdele, r, conj_eq_iff_re.1 (congrFun (congrArg Prod.fst x.2.star_eq) v)]
    · simp [realAdele, r]
  let ι : R →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) :=
    .mk' (fun a ↦ r ⟨toAdele a, (star_toAdele _).trans (by simp [star])⟩) (by simp [r, funext_iff])
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ :=
    exists_fundamentalDomain_real ι (fun _ _ ↦ rfl) fun _ ↦ rfl
  have h_inj : Injective ι := by simp [Injective, ι, r]
  let s : R ≃+ ι.range := ι.ofInjective h_inj
  have : Countable ι.range := s.surjective.countable
  let μ : Measure ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) := volume.prod volume
  have h_fund : IsAddFundamentalDomain ι.range (Ω ×ˢ selfAdjointCodifferent E 1) μ :=
    .mk' (hΩ.prod (isOpen_selfAdjointCodifferent ..).measurableSet).nullMeasurableSet
      fun x ↦ s.existsUnique_congr_right.1 (h_unique x)
  refine ⟨ι, Ω, h_inj, fun a z ↦ realAdele_add _ z, h_bdd, h_fund, fun β hβ ↦ ?_⟩
  split_ifs with hβ0
  · simpa [hβ0, μ, measureReal_def] using congrArg ((↑) : ℝ → ℂ) h_vol
  -- Translating `z` by `t + star t` multiplies the integral by `stdAddChar(βt)`. If the integral
  -- is not zero, then `stdAddChar(βt) = 1` for all adeles `t`, so `β = 0`.
  contrapose hβ0
  refine IsDualFamily.eq_zero_of_forall_eq_one (B₀ := ratAdeles E) β fun t ↦
    (right_eq_mul₀ (right_ne_zero_of_mul hβ0)).1 ?_
  let χ (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : ℂ :=
    stdAddChar E ((2⁻¹ : E) * (realAdele z * β))
  let w : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) := r ⟨t + star t, .add_star_self t⟩
  have h_periodic (a : ι.range) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      χ (a +ᵥ z) = χ z := by
    obtain ⟨_, b, rfl⟩ := a
    simp [χ, ι, realAdele_add, AddSubgroup.vadd_def, add_mul, mul_add, ← toAdele.map_mul,
      -map_mul, map_add_eq_mul]
  have h_shift (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      χ (w + z) = stdAddChar E (β * t) * χ z := by
    rw [← stdAddChar_inv_two_mul_add_star]
    simp [χ, w, realAdele_add, hβ, -map_mul, add_mul, mul_add, mul_comm _ t, map_add_eq_mul]
  open scoped _root_.Pointwise in
  calc ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ z ∂μ
      = ∫ z in w +ᵥ Ω ×ˢ (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))), χ z ∂μ :=
        h_fund.setIntegral_eq (h_fund.vadd_of_comm w) h_periodic
    _ = ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ (w + z) ∂μ :=
        (measurePreserving_vadd w μ).setIntegral_image_emb (measurableEmbedding_addLeft w) _ _
    _ = stdAddChar E (β * t) * ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ z ∂μ := by
        simp_rw [h_shift, integral_const_mul]

/-- An adelic isometry keeps the norm of a rational vector: for `h` in the adelic unitary group and
a rational `ξ`, the vector `h⁻¹ ξ` has the norm `ξ* ξ`, read as a principal adele. -/
lemma New.star_adeleMatrix_mulVec_dotProduct {E κ : Type} [Field E] [CMType E] [Fintype κ]
    [DecidableEq κ] (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) :
    star (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) ⬝ᵥ h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ =
      toAdele (star ξ ⬝ᵥ ξ) := by
  -- These are the coordinates of `ξ` at the point of the space moved by `h`.
  have h_move : star (((stdSpace E κ).move h).vecAtPoint ξ) ⬝ᵥ
      ((stdSpace E κ).move h).vecAtPoint ξ = toAdele (star ξ ⬝ᵥ ξ) := by
    simpa using ((stdSpace E κ).move h).stdForm_vecAtPoint ξ ξ
  rw [vecAtPoint_move] at h_move
  simpa [vecAtPoint] using h_move

/-- Unfolding over a fundamental domain `D` of a countable group `Γ` of translations, enumerated by
`e`: if `P (e i +ᵥ z) = T i (F z)` for continuous linear functionals `T i` with summable norms and
`F` is integrable on `D`, then `P` is integrable and `∫ P = ∑' i, T i (∫_D F)`. -/
lemma New.integrable_and_integral_eq_tsum_of_fundamentalDomain {A X I : Type*} [AddCommGroup A]
    [MeasurableSpace A] {μ : Measure A} {Γ : AddSubgroup A} [Countable Γ] [MeasurableConstVAdd Γ A]
    [VAddInvariantMeasure Γ A μ] {D : Set A} (hD : IsAddFundamentalDomain Γ D μ)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (e : I ≃ Γ) {T : I → X →L[ℂ] ℂ}
    (hT : Summable fun i : I ↦ ‖T i‖) {F : A → X} (hF : IntegrableOn F D μ) {P : A → ℂ}
    (hP_meas : AEStronglyMeasurable P μ) (hPF : ∀ (i : I) (z : A), P (e i +ᵥ z) = T i (F z)) :
    Integrable P μ ∧ ∫ z, P z ∂μ = ∑' i : I, T i (∫ z in D, F z ∂μ) := by
  have h_int : Integrable P μ := by
    refine ⟨hP_meas, ?_⟩
    calc ∫⁻ z, ‖P z‖ₑ ∂μ = ∑' i : I, ∫⁻ z in D, ‖T i (F z)‖ₑ ∂μ := by
          simp [hD.lintegral_eq_tsum'', ← e.tsum_eq, hPF]
      _ ≤ ∑' i : I, ∫⁻ z in D, ‖T i‖ₑ * ‖F z‖ₑ ∂μ := by
          gcongr with i z
          exact (T i).le_opENorm _
      _ < ⊤ := by
          simpa [lintegral_const_mul', ENNReal.tsum_mul_right] using
            ENNReal.mul_lt_top hT.tsum_ofReal_lt_top hF.2
  refine ⟨h_int, ?_⟩
  simp [hD.integral_eq_tsum'' P h_int, ← e.tsum_eq, hPF, (T _).integral_comp_comm hF]

/-! ### The factors at the infinite places and the class sum -/

/-- The density of `Φ₀` at `α`: the condition `x* x = α` is detected by the phase
`ψ_f(z (x* x - α) / 2)`, integrated over the self-adjoint finite adeles `z`. The measure of `z`
gives the codifferent the volume `1`, and that of each coordinate of `x` gives `Ô` the volume
`volÔ E`. -/
noncomputable def New.normDensity {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    (Φ₀ : (κ → 𝔸f E) → NNReal) (α : 𝔸f E) : ℂ :=
  ∫ z : selfAdjoint (𝔸f E), ∫ x : κ → 𝔸f E,
    (ψf E ((2⁻¹ : E) * (z.1 * (star x ⬝ᵥ x - α))) : ℂ) ∂volume.withDensity fun x ↦ Φ₀ x

/-- Laplace's integral for 1/Γ: for an integer k ≥ 1 and real x ≥ 0, the integral over real z of
e^{2πixz} (1 + 2πiz)^{−(k+1)} equals x^k e^{−x} / k!. -/
lemma New.integral_fourierChar_mul_inv_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    ∫ z : ℝ, 𝐞 (x * z) * ((1 + 2 * π * Complex.I * z : ℂ) ^ (k + 1))⁻¹ =
      x ^ k * cexp (-x) / k ! := by
  -- The function `g` is the Fourier transform of the density `p` (`laplace_pow`); invert.
  let g (z : ℝ) : ℂ := ((1 + 2 * π * .I * z) ^ (k + 1))⁻¹
  let p (t : ℝ) : ℂ := toNNReal t ^ k * cexp (-t) / k.factorial
  have hg : g = 𝓕 p := by
    ext z
    calc g z = (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ k * cexp (-(1 + 2 * π * .I * z) * t)) / k ! := by
          rw [laplace_pow (by simp) k, div_div_cancel_left' (mod_cast k.factorial_ne_zero)]
      _ = 𝓕 p z := by
          rw [fourier_eq', ← integral_div, ← integral_indicator measurableSet_Ioi]
          congr with t
          rcases lt_or_ge 0 t with ht | ht
          · simp [p, ht, ht.le, Complex.exp_add, add_mul, Complex.exp_neg]
            ring_nf
          · simp [p, ht, Nat.one_le_iff_ne_zero.mp hk]
  -- The density is integrable because its integral `g 0 = 1` is not zero.
  have h_ne : 𝓕 p 0 ≠ 0 := by simp [← hg, g]
  have p_int : Integrable p := .of_integral_ne_zero (by simpa [fourier_eq] using h_ne)
  -- As `k + 1 ≥ 2`, we have `‖g z‖ ≤ (1 + (2 π z) ^ 2)⁻¹`.
  have h_norm (z : ℝ) : ‖g z‖ ≤ (1 + (2 * π * z) ^ 2)⁻¹ := calc
    ‖g z‖ = (√(1 + (2 * π * z) ^ 2) ^ (k + 1))⁻¹ := by simp [g, norm_eq_sqrt_sq_add_sq]
    _ ≤ (√(1 + (2 * π * z) ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by simp [sq_nonneg]) (Nat.succ_le_succ hk))
    _ = (1 + (2 * π * z) ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have g_int : Integrable g := (integrable_inv_one_add_sq.comp_mul_left' two_pi_pos.ne').mono'
    (by fun_prop) (.of_forall h_norm)
  have h_inv : 𝓕⁻ g x = p x := by
    rw [hg, p_int.fourierInv_fourier_eq (by rwa [← hg]) (by fun_prop)]
  simpa [fourierInv_eq, hx, g, p, Circle.smul_def] using h_inv

/-- For `n ≥ 2` and `a ≥ 0`, the integral over real `t` of `𝐞 (a t)` times the `n`-th power of the
Gaussian integral `∫_ℂ exp (-(1 + 2πit) |w|²) dw` is `πⁿ aⁿ⁻¹ e^(-a) / (n-1)!`, by Laplace's
integral for 1/Γ. This is Fourier inversion for the fiber integrals of `exp (-x* x)` on `ℂⁿ`: the
sphere `x* x = a` has the mass `πⁿ aⁿ⁻¹ / (n-1)!` for the measure `dx / d(x* x)`. -/
lemma New.integral_fourierChar_mul_gaussian_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, 𝐞 (a * t) * (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * t) * ‖w‖ ^ 2)) ^ n =
      π ^ n / (n - 1)! * a ^ (n - 1) * cexp (-a) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have h_gauss (t : ℝ) : ∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * t) * ‖w‖ ^ 2) =
      π * (1 + 2 * π * Complex.I * t)⁻¹ := by
    rw [integral_cexp_neg_mul_sq_norm (by simp)]
    simp [division_def]
  simp_rw [h_gauss, mul_pow, inv_pow, mul_left_comm _ ((π : ℂ) ^ (k + 1)), integral_const_mul,
    integral_fourierChar_mul_inv_pow (show 1 ≤ k by omega) ha, Nat.add_sub_cancel]
  ring

/-- By Fubini, the integral over the adelic vectors `x` of the Gaussian times `Φ₀`, twisted by the
phase `ψ (z (x* x - α) / 2)`, with `ψ = stdAddChar E` and `z` read as an adele by `realAdele` (real
components at the infinite places, `z.2` at the finite ones), is the product over the real
components `t` of `z` of `𝐞 (α t)` times a Gaussian integral over `ℂⁿ`, times the integral over the
finite adelic vectors. Here `α` at an infinite place `v` is read as the real part of its embedding
`Φ v α` of the CM type. -/
lemma New.integral_gaussian_mul_stdAddChar {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] (Φ₀ : LocallyConstant (κ → 𝔸f E) NNReal) (α : E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
    ∫ x : κ → 𝔸 E, cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) *
        Φ₀ (fun i : κ ↦ (x i).2) *
        stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α))) =
      (∏ v : InfinitePlace E, 𝐞 ((Φ v α).re * z.1 v) *
          (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖w‖ ^ 2)) ^ card κ) *
        ∫ x : κ → 𝔸f E, (ψf E ((2⁻¹ : E) * (z.2.1 * (star x ⬝ᵥ x - α))) : ℂ)
          ∂volume.withDensity fun x : κ → 𝔸f E ↦ Φ₀ x := by
  -- Both sides are one integral over the vectors of pairs (infinite part, finite part).
  have h_infinite : ∏ v : InfinitePlace E, 𝐞 ((Φ v α).re * z.1 v) *
        (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖w‖ ^ 2)) ^ card κ =
      ∫ y : κ → InfinitePlace E → ℂ, (∏ v, (𝐞 ((Φ v α).re * z.1 v) : ℂ)) *
        ∏ i, ∏ v, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖y i v‖ ^ 2) := by
    rw [prod_mul_distrib, prod_pow, ← integral_fintype_prod_volume_eq_prod,
      ← integral_fintype_prod_volume_eq_pow, ← integral_const_mul]
  rw [h_infinite, integral_withDensity_eq_integral_smul Φ₀.continuous.measurable,
    ← integral_prod_mul, ← Measure.volume_eq_prod,
    ← (volume_measurePreserving_arrowProdEquivProdArrow ..).integral_comp']
  congr with x
  simp [MeasurableEquiv.arrowProdEquivProdArrow, dotProduct, stdAddChar, realAdele, map_ofNat,
    fourierChar, ← Complex.exp_add, ← Complex.exp_sum, mul_mul_mul_comm _ (Φ₀ _ : ℂ),
    sum_comm (γ := κ), ← ofReal_pow, sum_mul, ← sum_neg_distrib, ← sum_add_distrib,
    NNReal.smul_def, fst_sum, conj_mul', mul_sum, snd_sum]
  -- It remains to compare the exponents at each infinite place.
  refine .inl (congrArg cexp ?_)
  simp only [ofReal_pow]
  congr with v
  simp [← mul_sum]
  ring

/-- Let `c` be a function on the finite unitary group `Gf E κ` of x*x that is right invariant under
a level `K` (an open subgroup of the stabilizer `K₀` of the standard lattice) and, read on the
adelic group, left invariant under the rational points `Γ`. Its class sum is the index
`stdLevelIndex K = [K₀ : K]` times its integral over the adelic quotient, for the measure
`quotMeasure`. -/
lemma New.classSum_eq_mul_integral {E κ : Type} [Field E] [CMType E] [Fintype κ] [DecidableEq κ]
    (K : Subgroup (Gf E κ)) [hK : IsLevel K] {c : Gf E κ → ℝ}
    (left : (stdSpace E κ).Γ.FixesLeft fun h : G E 1 ↦ c h.2)
    (right : ∀ k ∈ K, ∀ x : Gf E κ, c (x * k) = c x) :
    classSum stdRatPoints K c =
      stdLevelIndex K * ∫ x : G E 1, c x.2 ∂(stdSpace E κ).quotMeasure := by
  have h_level : K ≤ rightStabilizer c := right
  have h_left : (stdSpace E κ).Γf.FixesLeft c := by
    rintro _ ⟨γ, rfl⟩ g
    exact left _ ⟨γ, rfl⟩ (1, g)
  rw [← classIntegral_eq_classSum h_level]
  exact Space.classIntegral_eq_integral ⟨h_left, Subgroup.isOpen_mono h_level hK.isOpen⟩ K

end OneVector

/-! ## Estimate for the ratio of consecutive masses -/

section MassRatio

open _root_.NumberField _root_.Real _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Matrix _root_.Matrix

/-- The density of the indicator of `L = Ôⁿ` at `1` (`New.normDensity`) is close to
`vol L = volÔ E ^ n`, with `volÔ E` the measure of `Ô`: if it is `x · vol L ≠ 0`, then
`|x - 1| ≤ 2^(-u-1)`, for `n ≥ 4 u + 12` and `8 f ≤ 2^u`, with `f` the number of infinite
places. -/
lemma New.norm_sub_one_le_of_normDensity_eq {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {u : ℕ} (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hn : 4 * u + 12 ≤ Fintype.card n)
    {x : ℂ} (x_ne : x ≠ 0)
    (hx : normDensity ((stdLattice E n : Set (n → 𝔸f E)).indicator 1) 1 =
      x * volÔ E ^ Fintype.card n) :
    ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ := by
  -- The density is `∫ F`, where `F z` is the Gauss sum of `L` at `z`.
  let F (z : selfAdjoint (𝔸f E)) : ℂ := ∫ y in (stdLattice E n : Set (n → 𝔸f E)),
    (ψf E ((2⁻¹ : E) * (z.1 * (star y ⬝ᵥ y - 1))) : ℂ)
  have h_integral : ∫ z, F z = x * volÔ E ^ Fintype.card n := by
    rw [← hx, normDensity]
    have h_density : (fun y : n → 𝔸f E ↦
        (((stdLattice E n : Set (n → 𝔸f E)).indicator 1 y : NNReal) : ENNReal)) =
        (stdLattice E n : Set (n → 𝔸f E)).indicator 1 :=
      funext (ENNReal.coe_indicator _ _)
    rw [h_density, withDensity_indicator_one isOpen_stdLattice.measurableSet]
  have F_int : Integrable F := .of_integral_ne_zero (by simp [h_integral, x_ne])
  let C : Set (selfAdjoint (𝔸f E)) := selfAdjointCodifferent E 1
  have meas : MeasurableSet C := (isOpen_selfAdjointCodifferent E 1).measurableSet
  -- The Gauss sum bound `∫ ‖F‖ ≤ ζ(2u + 5) vol L`, where `ζ(2u + 5) ≤ 1 + 2⁻¹ ^ (u + 1)` by `hu`.
  have zeta : idealZeta (Ô E) (u + 1 + u + 4) ^ 1 ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) :=
    idealZeta_intAdeles_pow_le (u + 1) (by grind [finrank_eq_two_mul_card_infinitePlace])
  have gauss : ∫⁻ z, ‖F z‖ₑ ≤ idealZeta (Ô E) (u + 1 + u + 4) * volÔ E ^ Fintype.card n :=
    lintegral_gauss_sum_le_idealZeta (le_two_of_pow_le_ofReal zeta) (by omega) 1
  -- On `C`, of measure `1`, the character is trivial on `L`, so `F = vol L` there:
  -- `y* y - 1 = t + t̄` with `t = (y* y - 1) * traceOneAdele` integral, and
  -- `ψf E ((w + w̄) / 2) = ψf E w` (`ψf_inv_two_mul_add_star`) for `w = z t`.
  have main : ∫ z in C, F z = volÔ E ^ Fintype.card n := by
    have F_eq (z : selfAdjoint (𝔸f E)) (hz : z ∈ C) :
        F z = ∫ _ in (stdLattice E n : Set (n → 𝔸f E)), ((1 : Circle) : ℂ) := by
      refine setIntegral_congr_fun isOpen_stdLattice.measurableSet fun y hy ↦ congrArg _ ?_
      have ht : (star y ⬝ᵥ y - 1) * traceOneAdele ∈ Ô E :=
        mul_mem (sub_mem (star_dotProduct_mem hy hy) (one_mem _)) traceOneAdele_mem
      simpa [← mul_add, ← star_dotProduct] using (ψf_inv_two_mul_add_star _).trans (hz _ ht)
    simpa [C, coe_stdLattice, volume_pi_pi, Measure.real] using
      setIntegral_congr_fun (μ := volume) meas F_eq
  -- The part of `∫ F` off `C` is `(x - 1) vol L`; in `gauss` the part on `C` uses up `vol L`.
  have h_compl : ∫ z in Cᶜ, F z = (x - 1) * volÔ E ^ Fintype.card n := by
    rw [setIntegral_compl meas F_int, h_integral, main, sub_one_mul]
  have h_bound : ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤
      .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n :=
    calc ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤ (∫⁻ z in C, ‖F z‖ₑ) + ∫⁻ z in Cᶜ, ‖F z‖ₑ :=
        add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _)
      _ = ∫⁻ z, ‖F z‖ₑ := lintegral_add_compl _ meas
      _ ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n := by
        grw [gauss, ← zeta, pow_one]
  rw [main, h_compl] at h_bound
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  simpa (disch := finiteness) [rd_pos, abs_of_pos, volÔ_eq, ← ENNReal.toReal_le_toReal,
    ENNReal.toReal_add, add_mul] using h_bound

end MassRatio
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.GaussianShape
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gaussian shape of the coefficient

Near `1` the coefficient `l.dsCoeff g` of a discrete series with a large gap is nearly the phase
`exp (tr μ log g)` times a number in `[0, 1]`, where `μ` is the weight `l.lowestKType`
(`exists_norm_dsCoeff_div_cexp_sub_le`). The coefficient is a mean over `K` of a quotient of
products of minors, and the estimates for one minor are multiplied over the sets `{i | t ≤ w i}` of
a weight `w`. In the comments, `λ^ρ` is `paramAddRho l`, `Q_w` is `gapWeightedNormSq w`, and `ĝ` is
`reducedExp ε l Z`. The Gaussian is `exp (-q)` with `q = Q_{-λ^ρ} (log g) / 4`; note `Q_{-w} = Q_w`.
Except in the first section, the norm of a matrix is the Frobenius norm.

* `USign ε` is the unitary group of the form `diag ε`; `K = maxCompactU ε` is its subgroup of
  unitary matrices, with the Haar measure `haarK ε` of mass one.
* `l : HCParam ε` is a doubled Harish-Chandra parameter `2λ`; `paramAddRho l` is `λ + ρ` and
  `l.lowestKType` is `λ + ρ - 2ρ_c`.
* `weightMinors w g` is the product over `t : ℤ` of the principal minors of `g` on the sets
  `{i | t ≤ w i}`, those with `t ≤ 0` divided by `det g`; `w.kTypeNormSq` is the mean of its
  squared modulus over `K`.
* `l.flenstedJensen g z` is the mean over `k ∈ K` of
  `weightMinors μ (g k) * conj (weightMinors μ k) / weightMinors (-paramAddRho l) (kᴴ z k)`,
  divided by `μ.kTypeNormSq` (Flensted-Jensen's integral); the matrix coefficient `l.dsCoeff` is
  defined through it.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Ring _root_.Complex _root_.ComplexConjugate

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε} {δ T q : ℝ}
  {h L A : ℕ} {a b : ℤ} {w : n → ℤ} {Z : Matrix n n ℂ}

section Dimension

open _root_.Matrix.Norms.L2Operator

/-- Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` (the entries of `λ` are distinct, and those
with different signs `ε` are this far apart) and `|l i| ≤ L`. Then the mean `μ.kTypeNormSq` over
`K = maxCompactU ε` of the squared modulus of the highest weight coefficient `weightMinors μ`, for
`μ = l.lowestKType`, is at least `1 / (4 (2000 (n + L + 1) ^ 6) ^ (2 n ^ 2))`. -/
lemma one_le_pow_mul_kTypeNormSq [Nonempty n] (hl : l.HasLargeGap A) (hL : ∀ i : n, |l i| ≤ L) :
    1 ≤ (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * (4 * l.lowestKType.kTypeNormSq) := by
  -- Compare volume and integral on `K`, which has mass one: all of `K` lies in the unit ball for
  -- the operator norm (opened in this section), and `l.dsCoeff k = weightMinors μ k` there.
  have h_univ : {k : maxCompactU ε | ‖(k : Matrix n n ℂ)‖ ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦
      (CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup ⟨_, k.property⟩)).le
  have h_ball : haarK ε {k : maxCompactU ε | ‖(k : Matrix n n ℂ)‖ ≤ 1} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * 1 ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (∫ k : maxCompactU ε, 4 * ‖l.dsCoeff k‖ ^ 2 ∂haarK ε) :=
    measure_ball_le_integral_dsCoeff (hg := hl) hL (haarK ε) (maxCompactU ε).subtype
      integrable_of_compactSpace 1 le_rfl
  rw [← ENNReal.one_le_ofReal, ENNReal.ofReal_mul (by positivity)]
  simpa [h_univ, dsCoeff_of_mem_maxCompactU, integral_const_mul] using h_ball

/-- Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` and `|l i| ≤ L`, and let `T` be at least
`1`, `n ^ 2` and `n ^ 2 log (n + L + 1)`. Then the mean `μ.kTypeNormSq` over `K = maxCompactU ε` of
the squared modulus of the highest weight coefficient `weightMinors μ`, for `μ = l.lowestKType`, is
at least `exp (-5000 T)`. The inverse of `μ.kTypeNormSq` plays the part of the dimension of the
lowest `K`-type, so this takes the place of the bound from Weyl's dimension formula. -/
lemma exp_neg_le_kTypeNormSq [Nonempty n] (hl : l.HasLargeGap A) (hL : ∀ i : n, |l i| ≤ L)
    (hT : 1 ≤ T) (hT_card : card n ^ 2 ≤ T)
    (hT_log : card n ^ 2 * Real.log (card n + L + 1) ≤ T) :
    Real.exp (-(5000 * T)) ≤ l.lowestKType.kTypeNormSq := by
  have h_pos : 0 < l.lowestKType.kTypeNormSq := kTypeNormSq_pos l.lowestKType
  -- Take logarithms in the lower bound.
  have h_log : 0 ≤ 2 * card n ^ 2 * (Real.log 2000 + 6 * Real.log (card n + L + 1)) +
      (Real.log 4 + Real.log l.lowestKType.kTypeNormSq) := by
    simpa (disch := positivity) [Real.log_mul, Real.log_pow] using
      Real.log_nonneg (one_le_pow_mul_kTypeNormSq hl hL)
  -- Here `log 2000 ≤ 2000` and `log 4 ≤ 4` suffice.
  have h_mul : (card n : ℝ) ^ 2 * Real.log 2000 ≤ card n ^ 2 * 2000 := by
    grw [Real.log_le_self (by norm_num)]
  exact (Real.le_log_iff_exp_le h_pos).1
    (by linarith [Real.log_le_self (zero_le_four : (0 : ℝ) ≤ 4)])

end Dimension

open _root_.Matrix.Norms.Frobenius

/-- **Gaussian shape.** Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` and `|l i| ≤ L`, let `T`
be at least `1`, `n ^ 2` and `n ^ 2 log (n + L + 1)`, and let `δ T ≤ 10 ^ (-12)`. For `g` in the
unitary group `USign ε` of the form `diag ε` with `‖g - 1‖ ≤ δ` (Frobenius norm), the discrete
series coefficient `l.dsCoeff g`, divided by the phase `exp (tr μ log g)`, is within
`ϱ / 10 + exp (-100 T)` of a number `ϱ ∈ [0, 1]`; the proof takes a Gaussian in `log g` for `ϱ`. -/
lemma exists_norm_dsCoeff_div_cexp_sub_le [Nonempty n] (hl : l.HasLargeGap A)
    (hL : ∀ i : n, |l i| ≤ L)
    {g : USign ε} (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ δ) (hT : 1 ≤ T) (hT_card : card n ^ 2 ≤ T)
    (hT_log : card n ^ 2 * Real.log (card n + L + 1) ≤ T) (hδT : δ * T ≤ 1e-12) :
    ∃ ϱ ∈ Set.Icc (0 : ℝ) 1,
      ‖l.dsCoeff g / cexp (intDiagonal l.lowestKType * logOneAdd ((g : Matrix n n ℂ) - 1)).trace -
          ϱ‖ ≤ ϱ / 10 + Real.exp (-100 * T) := by
  -- Take `ϱ = exp (-q)` with `q = gapWeightedNormSq (-λ^ρ) Z / 4`, where `Z = log g` and
  -- `λ^ρ = paramAddRho l`.
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hg
  have hδ_le : δ ≤ 1e-12 := (le_mul_of_one_le_right hδ_nonneg hT).trans hδT
  have hg_half : ‖(g : Matrix n n ℂ) - 1‖ ≤ 2⁻¹ := by linarith
  set Z : Matrix n n ℂ := logOneAdd ((g : Matrix n n ℂ) - 1)
  have hZ_mem : Z ∈ unitaryLie (signMatrix ε) := logOneAdd_mem_unitaryLie g hg_half
  have hZ_le : ‖Z‖ ≤ 2 * δ := (norm_logOneAdd_le hg_half).trans (by linarith)
  set q : ℝ := gapWeightedNormSq (-paramAddRho l) Z / 4 with hq
  have hq_nonneg : 0 ≤ q := by positivity
  refine ⟨Real.exp (-q), ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
  -- Step 1: a mean over `K`. The unipotent factors of `reducedExp ε l Z` do not change the
  -- integral.
  have h_dsCoeff_eq : l.dsCoeff g = l.flenstedJensen 1 (reducedExp ε l Z) := by
    rw [flenstedJensen_reducedExp hl (by linarith), exp_logOneAdd hg_half, add_sub_cancel,
      dsCoeff_eq_flenstedJensen hl (one_mem _)
        (by simpa using isAccretive_of_norm_sub_one_lt (hg.trans_lt (by linarith))),
      inv_one, one_mul]
  have h_denom (k : maxCompactU ε) : ∃ r : ℂ,
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * k) =
        cexp (q - (intDiagonal l.lowestKType * Z).trace - r) ∧
      ‖r‖ ≤ 5 * 10 ^ 5 * (2 * δ) * (q + gapWeightedNormSq l.lowestKType k + card n ^ 2) :=
    exists_weightMinors_neg_paramAddRho_eq_cexp hl hZ_mem (by linarith) hZ_le hq k
  choose r hr_eq hr_le using h_denom
  have h_mean : l.dsCoeff g / cexp (intDiagonal l.lowestKType * Z).trace - Real.exp (-q) =
      (∫ k : maxCompactU ε,
          (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
    rw [h_dsCoeff_eq, flenstedJensen_div_exp_sub (det_reducedExp.trans_ne (exp_ne_zero _)) hr_eq]
  -- Step 2: the integrand is small where `r k` is not.
  have h_point (k : maxCompactU ε) :
      ‖(‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1)‖ ≤
        Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2 + Real.exp (-(5100 * T)) := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_norm_exp_sub_one_le hT hδ_nonneg hδT hq_nonneg (gapWeightedNormSq_nonneg _ _)
      (sq_nonneg _) hT_card (sq_nonneg _) (norm_weightMinors_sq_le_exp l.lowestKType k)
      ((hr_le k).trans_eq (by ring))
  -- Integrate this bound, and use the lower bound for `l.lowestKType.kTypeNormSq`.
  have h_sq : Integrable (fun k : maxCompactU ε ↦
      Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2) (haarK ε) :=
    integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  have h_pos : 0 < l.lowestKType.kTypeNormSq := kTypeNormSq_pos l.lowestKType
  rw [h_mean, norm_div, Complex.norm_of_nonneg h_pos.le, div_le_iff₀ h_pos]
  calc _ ≤ ∫ k : maxCompactU ε, Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2 +
          Real.exp (-(5100 * T)) ∂haarK ε :=
        norm_integral_le_of_norm_le (h_sq.fun_add (integrable_const _)) (.of_forall h_point)
    _ = Real.exp (-q) / 10 * l.lowestKType.kTypeNormSq +
          Real.exp (-100 * T) * Real.exp (-(5000 * T)) := by
        rw [← Real.exp_add, show -100 * T + -(5000 * T) = -(5100 * T) by ring]
        simp [integral_add h_sq (integrable_const _), integral_const_mul]
    _ ≤ (Real.exp (-q) / 10 + Real.exp (-100 * T)) * l.lowestKType.kTypeNormSq := by
        grw [exp_neg_le_kTypeNormSq hl hL hT hT_card hT_log, add_mul]

end New.DiscreteSeries
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Periods
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

open _root_.Matrix.Norms.L2Operator in
/-- Let `j` and `φ`, defined on a group `S`, satisfy `IsLaplaceDatum` (so `φ` is imaginary). Let the
doubled parameters `l`, `k` have gap `500 · (dimension)³ + h` and entries bounded by `L`, with
`card n + card m + L ≤ β`. Suppose `j s = (g, g')` and the block diagonal sum `g ⊕ g'` is within
`(200 β⁵)⁻¹` of `1` in the operator norm. Then `laplaceIntegrand` at `s` has norm at least `1 / 4`,
as each coefficient has norm at least `1 / 2`. -/
lemma IsLaplaceDatum.one_div_four_le_norm_laplaceIntegrand {n m X S : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] [DecidableEq X] [Group S] [Nonempty n]
    [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {τ : X → m} {B β : ℝ}
    {L M h : ℕ} {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × USign η} {φ : S → ℂ}
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) {s : S}
    (hs : ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    1 / 4 ≤ ‖l.laplaceIntegrand k j φ s‖ := by
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨h_fst, h_snd⟩ : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ ∧
      ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ := by
    rwa [norm_sum_sub_one, max_le_iff] at hs
  have hl_half : 2⁻¹ ≤ ‖l.dsCoeff (j s).1‖ := half_le_norm_dsCoeff hl_le (by linarith) h_fst
  have hk_half : 2⁻¹ ≤ ‖k.dsCoeff (j s).2‖ := half_le_norm_dsCoeff hk_le (by linarith) h_snd
  calc (1 / 4 : ℝ) = 2⁻¹ * 2⁻¹ := by norm_num
    _ ≤ ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by gcongr
    _ = ‖l.laplaceIntegrand k j φ s‖ := (h_datum.norm_laplaceIntegrand s).symm

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] [Nonempty n] [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε}
  {k : HCParam η} {τ : X → m} {B β T : ℝ} {L M h : ℕ} {e : X ⊕ Fin M ≃ n}
  {j : S →* USign ε × USign η} {φ : S → ℂ}

section Cone

open _root_.Matrix.Norms.Frobenius

/-- **The cone near the identity.** Let `j` and `φ` satisfy `IsLaplaceDatum`: in particular `φ` is
additive, and for `(g, g') = j s` it is `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))`. Let both
parameters have gap `500 · (dimension)³ + h` and entries bounded by `L`, let
`card n + card m + L ≤ β` and `log β ≥ 1`, put `T = (card n + card m)² log β` and let `δ T ≤ 10⁻¹²`.
If `g - 1` and `g' - 1` have Frobenius norm at most `δ`, then `z = laplaceIntegrand s` lies in the
cone `‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) {δ : ℝ} (hδ : δ * T ≤ 1e-12)
    {s : S} (h_fst : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ δ)
    (h_snd : ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ δ) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  -- The phases cancel, so the value is close to a product of two numbers in `[0, 1]`.
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  have hT_one : 1 ≤ T := by nlinarith
  have hδ_half : δ ≤ 2⁻¹ := by nlinarith [(norm_nonneg _).trans h_fst]
  have h_dim (d : ℝ) (hd : 1 ≤ d) (hd' : d + 1 ≤ card n + card m) :
      d ^ 2 ≤ T ∧ d ^ 2 * (d + L + 1).log ≤ T := by
    have h_sq : d ^ 2 ≤ (card n + card m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h_log : (d + L + 1).log ≤ β.log := log_le_log (by positivity) (by linarith)
    refine ⟨by nlinarith, ?_⟩
    rw [hT]
    exact mul_le_mul h_sq h_log (log_nonneg (by linarith)) (sq_nonneg _)
  obtain ⟨hn_sq, hn_log⟩ := h_dim (card n) hn_pos (by linarith)
  obtain ⟨hm_sq, hm_log⟩ := h_dim (card m) hm_pos (by linarith)
  set ratio_l : ℂ := l.dsCoeff (j s).1 /
    cexp (intDiagonal l.lowestKType * logOneAdd (subOnePair j s).1).trace with h_ratio_l
  set ratio_k : ℂ := (-k).dsCoeff (j s).2 /
    cexp (intDiagonal (-k).lowestKType * logOneAdd (subOnePair j s).2).trace with h_ratio_k
  -- The phase at the matrix logarithms `logOneAdd` of the two components of `j s` is still `φ s`.
  have h_prod : l.laplaceIntegrand k j φ s = ratio_l * ratio_k := by
    have h_phase : l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s :=
      h_datum.phase_logOneAdd s (h_fst.trans hδ_half) (h_snd.trans hδ_half)
    rw [h_ratio_l, h_ratio_k, laplaceIntegrand, ← h_phase, dsCoeff_neg hk]
    -- Unfold the phase as a difference of traces and use `exp (x - y) = exp x / exp y`.
    simp [phase, intDiagonal, field, ← diagonal_neg, Complex.exp_sub, Complex.exp_neg]
  obtain ⟨a, ha, ha_near⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, ‖ratio_l - a‖ ≤ a / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hl hl_le h_fst hT_one hn_sq hn_log hδ
  obtain ⟨c, hc, hc_near⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ‖ratio_k - c‖ ≤ c / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hk.neg (by simpa using hk_le) h_snd hT_one hm_sq hm_log hδ
  have h_exp : rexp (-100 * T) ∈ Set.Icc 0 1 := ⟨exp_nonneg _, exp_le_one_iff.2 (by linarith)⟩
  rw [h_prod]
  exact norm_le_two_mul_re_add (mul_nonneg ha.1 hc.1)
    (norm_mul_sub_mul_le ha hc h_exp ha_near hc_near)

/-- **The cone.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`: the weight of the lowest
`K`-type of `l` is `0` on `X` and decreases in `[-3 B, -B]` elsewhere, that of `k` is nonnegative
and `0` on `X`, the difference `φ` of the two phases is additive and imaginary, and the image of `j`
contains `U(X)`, placed in the two factors by `e` and `τ`. Let the entries of `l` and `k` be bounded
by `L`, let `card n + card m + L ≤ β` and `log β ≥ 1`, and put `T = (card n + card m)² log β`. Let
both doubled parameters have gap `500 · (dimension)³ + h` with `h ≥ 10³⁰ T³`. Then every value `z`
of `laplaceIntegrand` at an `s`, with `j s = (g, g')`, satisfies
`‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h)
    (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) (hh : 10 ^ 30 * T ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  have hT_one : 1 ≤ T := by
    have h_card : (1 : ℝ) ≤ card n + card m := mod_cast Nat.add_pos_left Fintype.card_pos _
    nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, T * ρ = 1e-13 := ⟨1e-13 / T, by field_simp⟩
  rcases le_total (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) (ρ ^ 2) with
    h_near | h_far
  · -- By localization the value at `s` is also taken at a `t` with `j t` within `4 ρ` of `1`.
    have hρ_pos : 0 < ρ := by nlinarith
    have hρ_le : ρ ≤ 6⁻¹ := by nlinarith
    obtain ⟨t, hθ, h_fst, h_snd⟩ : ∃ t : S,
        l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
        ‖(subOnePair j t).1‖ ≤ 4 * ρ ∧ ‖(subOnePair j t).2‖ ≤ 4 * ρ :=
      h_datum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le ρ hB hρ_pos hρ_le s h_near
    rw [hθ]
    exact h_datum.norm_laplaceIntegrand_le_mul_re_add_of_near hl hk hl_le hk_le hβ_le h_log_β hT
      (by nlinarith : 4 * ρ * T ≤ 1e-12) h_fst h_snd
  · -- Away from the maximal compact subgroups the gap makes the value itself small.
    have h_small : ‖l.laplaceIntegrand k j φ s‖ ≤ rexp (-100 * T) :=
      h_datum.norm_laplaceIntegrand_le_of_far hl hk hT_one hρ hh h_far
    linarith [exp_nonneg (-100 * T),
      neg_le_of_abs_le (abs_re_le_norm (l.laplaceIntegrand k j φ s))]

end Cone

open _root_.Matrix.Norms.L2Operator

/-- **The cone with a decaying error.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`. Let
the entries of `l` and `k` be bounded by `L`, let `log β ≥ 1` and `card n + card m + L ≤ β`, and put
`N = (card n + card m)²`. Let both doubled parameters have gap `500 · (dimension)³ + h`, with
`h ≥ 10³⁰ (N log β)³`. Write `j s = (g, g')` and `z` for the value at `s` of `laplaceIntegrand`.
Then `‖z‖ ≤ 2 re z + 6 β ^ (-50 N) (2 / ‖g ⊕ g'‖) ^ (9 N)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (hβ : 1 ≤ β.log)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re +
      6 * β⁻¹ ^ (50 * (card n + card m) ^ 2) *
        (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^
          (9 * (card n + card m) ^ 2) := by
  -- Combine the constant error of the cone with the decay `‖z‖ ≤ (2 / ‖g ⊕ g'‖) ^ (18 N)`.
  set N : ℕ := (card n + card m) ^ 2 with hN
  have hN_cast : (N : ℝ) = (card n + card m) ^ 2 := by simp [hN]
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_le
  have h_gap : 18 * N ≤ h := eighteen_mul_le_of_mul_pow_three_le
    (Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)) hβ (by rwa [hN_cast])
  have h_err : rexp (-100 * ((card n + card m : ℝ) ^ 2 * β.log)) = (β⁻¹ ^ (50 * N)) ^ 2 := by
    rw [← hN_cast, ← pow_mul, ← exp_log (inv_pos.2 hβ_pos), ← Real.exp_nat_mul, Real.log_inv]
    push_cast
    ring_nf
  have h_cone : ‖l.laplaceIntegrand k j φ s‖ ≤
      2 * (l.laplaceIntegrand k j φ s).re + 12 * (β⁻¹ ^ (50 * N)) ^ 2 :=
    (h_datum.norm_laplaceIntegrand_le_mul_re_add hl hk hB hl_le hk_le hβ_le hβ rfl hh s).trans_eq
      (by rw [h_err])
  have h_decay : ‖l.laplaceIntegrand k j φ s‖ ≤
      ((2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N)) ^ 2 :=
    (h_datum.norm_laplaceIntegrand_le_pow hl hk (by omega) s).trans_eq (pow_mul _ _ 2)
  exact norm_le_two_mul_re_add_mul (by positivity) (by positivity) h_cone h_decay

/-- **The pointwise bounds.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`, let the entries
of `l` and `k` be bounded by `L`, let `β ≥ 3` and `card n + card m + L ≤ β`, put
`N = (card n + card m)²`, and let both parameters have gap `500 · (dimension)³ + h` with
`h ≥ 10³⁰ (N log β)³`. Write `j s = (g, g')`, `G = (2 / ‖g ⊕ g'‖) ^ (9 N)` in the operator norm and
`z` for the value at `s` of `laplaceIntegrand`. Then `‖z‖ ≤ G` and
`‖z‖ ≤ 2 re z + 6 β ^ (-50 N) G`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ : 3 ≤ β) (hβ_le : card n + card m + L ≤ β)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h)
    {N : ℕ} (hN : N = (card n + card m) ^ 2) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N) ∧
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 6 * β⁻¹ ^ (50 * N) *
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N) := by
  have h_log : 1 ≤ β.log := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hβ)
  subst hN
  have h_gap : 18 * (card n + card m) ^ 2 ≤ h := eighteen_mul_le_of_mul_pow_three_le
    (Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)) h_log (by simpa using hh)
  exact ⟨h_datum.norm_laplaceIntegrand_le_pow hl hk (by omega) s,
    h_datum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow hl hk hB hl_le hk_le hβ_le h_log hh s⟩

variable [MeasurableSpace S] [MeasurableMul S] (ν : Measure S) [ν.IsMulRightInvariant]

/-- **Laplace's method.** Let `j : S →* U(ε) × U(η)` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`:
the weight of the lowest `K`-type of `l` is `0` at the indices `e (inl x)`, `x : X`, and decreases
in `[-3 B, -B]` elsewhere, that of `k` is nonnegative and `0` on the image of `τ`, the difference
`φ` of the two phases is additive and imaginary, and the image of `j` contains `U(X)`, placed in the
two factors by `e` and `τ`. Let the first component of `j` be proper and the second continuous, and
let `ν` be a right invariant measure on `S` that is finite on compact sets. Let the entries of the
Harish-Chandra parameters `l = 2λ`, `k` (doubled) be bounded by `L`, let `β ≥ 10¹²` bound
`card n + card m + L`, and let both have gap `500 · (dimension)³ + h` with
`h ≥ 10³⁰ ((card n + card m)² log β)³`. Then the function `θ = laplaceIntegrand` is integrable, and
the volume of the set of `s` at which both components of `j s` have operator norm at most `β + 1` is
at most `β ^ (20 (card n + card m)²) ‖∫ θ‖`. -/
theorem IsLaplaceDatum.laplace_method [TopologicalSpace S] [BorelSpace S]
    [IsFiniteMeasureOnCompacts ν] (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hj : IsProperMap fun s : S ↦ (j s).1) (hj' : Continuous fun s : S ↦ (j s).2)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hβ_le : card n + card m + L ≤ β)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) :
    Integrable (l.laplaceIntegrand k j φ) ν ∧
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (card n + card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j φ s ∂ν‖) := by
  -- Integrate the pointwise bounds (cone and decay) along the proper map `J : s ↦ g ⊕ g'`, where
  -- `j s = (g, g')`, and compare the volumes of a large and a small ball by covering.
  have hβ16 : 16 ≤ β := le_trans (by norm_num) hβ
  set N : ℕ := (card n + card m) ^ 2 with hN
  let J : S →* USign (Sum.elim ε η) := (U.sum (signMatrix_sum ε η)).comp j
  have hJ : IsProperMap J := isProperMap_sum hj hj'
  let Large : Set S := {s : S | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖ ≤ β + 1}
  let UnitBall : Set S := {s | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ 1}
  let Small : Set S := {s : S | ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹}
  let G (s : S) : ℝ := (2 / ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N)
  have h_decay_cone : ∀ s : S, ‖l.laplaceIntegrand k j φ s‖ ≤ G s ∧ ‖l.laplaceIntegrand k j φ s‖ ≤
      2 * (l.laplaceIntegrand k j φ s).re + 6 * β⁻¹ ^ (50 * N) * G s :=
    h_datum.norm_laplaceIntegrand_le_two_mul_re_add hl hk hB hl_le hk_le (by linarith) hβ_le hh hN
  -- The decay makes `laplaceIntegrand` integrable.
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)
  obtain ⟨hG_int, hG_le⟩ : Integrable G ν ∧ ∫ s, G s ∂ν ≤ 16 ^ (9 * N) * ν.real UnitBall := by
    simpa only [mul_one] using integral_decay_le ν hJ (c := 9 * N) (by rw [card_sum]; omega) 1
  have hθ_cont : Continuous (l.laplaceIntegrand k j φ) := by
    have hj_cont : Continuous fun s : S ↦ (j s).1 := hj.continuous
    obtain rfl : (fun s : S ↦ l.phase k (subOnePair j s)) = φ := funext h_datum.phase_eq
    fun_prop [laplaceIntegrand, phase]
  have hθ_int : Integrable (l.laplaceIntegrand k j φ) ν :=
    hG_int.mono' hθ_cont.aestronglyMeasurable (.of_forall fun s ↦ (h_decay_cone s).1)
  -- The covering bound compares the large ball with the small one, on which the integrand has
  -- norm at least `1 / 4`.
  have h_small_fin : ν Small ≠ ⊤ := measure_ball_ne_top_of_isProperMap ν hJ _
  have h_cover : ν Large ≤ ENNReal.ofReal (β ^ (16 * N)) * ν Small := by
    simpa only [card_sum] using measure_large_ball_le_pow_mul_small_ball ν J hβ
  have h_cover_real : ν.real Large ≤ β ^ (16 * N) * ν.real Small := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ β ^ (16 * N))] using
      ENNReal.toReal_mono (by finiteness) h_cover
  have h_large_fin : ν Large ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h_cover
  have h_int : ν.real Small / 4 ≤ 2 * ‖∫ s, l.laplaceIntegrand k j φ s ∂ν‖ +
      6 * β⁻¹ ^ (50 * N) * (16 ^ (9 * N) * ν.real Large) := by
    refine (measureReal_div_four_le ν hθ_int hG_int (fun s ↦ (h_decay_cone s).2) fun s hs ↦
      h_datum.one_div_four_le_norm_laplaceIntegrand hl hk hl_le hk_le hβ_le hs).trans ?_
    grw [hG_le, measureReal_mono (s₁ := UnitBall) (s₂ := Large)
      (fun s hs ↦ norm_le_add_one_of_norm_sub_one_le (by linarith) hs) h_large_fin]
  refine ⟨hθ_int, (measure_mono fun s hs ↦ ?_).trans <|
    (ENNReal.le_ofReal_iff_toReal_le h_large_fin (by positivity)).2 <|
      le_pow_mul_of_le hβ16 hN_pos measureReal_nonneg (norm_nonneg _) h_cover_real h_int⟩
  simpa [Large, J, norm_coe_sum_eq_max] using hs

end New.DiscreteSeries

end LaplaceMethod
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.PositionGroup
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The group of a position

The elements `g` of `U(ε)` for which `g - 1` lowers the flag of a position form a closed subgroup
`R`. It maps to `U(η)` by the action `g'` on the image of `i₀` modulo `A_{≤ j₀ - 1}`, and it
carries an additive sum `σ`.

* The period over `R` in a stationary position is bounded below by Laplace's method
  (`IsStationary.integrable_periodIntegrand_and_measure_le`). The bound passes to a group that maps
  properly onto `R` (`IsStationary.period_lower_bound_of_surjective`).
* The pairing over `U(ε)` of a coefficient of `U(ε)` with a conjugated coefficient of `U(ε ⊕ 1)` is
  bounded below (`IsSteep.exists_volume_le_mul_norm_integral_dsCoeff`). This is the period in a
  stationary position with one vector `v₁`, where `R` is the stabilizer of `v₁` in `U(ε ⊕ 1)`, a
  conjugate of `U(ε)`.

Notions from other files:
* `USign ε` is the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of signs, and
  `formAdjoint ε η A` is the adjoint `A†` of `A : (ℂ^m, η) → (ℂ^n, ε)` for these forms.
* `IsPosition ε η d v i₀`: the columns `v₁, …, v_{j₀}` of `v`, `j₀ = d + 1`, are independent, their
  products vanish except that `v_{j₀}` has norm `±1`, `i₀` is an isometry into their orthogonal
  complement, and `card n = card m + 2 d + 1`.
* `LowersFlag d v Y σ`: `Y` maps the span `A_{≤ j}` of `v₁, …, v_j` into `A_{≤ j - 1}` for `j ≤ j₀`,
  and `σ` is the sum of the coefficients of `v_j` in `Y v_{j + 1}`.
* `InducesOn d v i₀ Y Y'`: `Y i₀ = i₀ Y'` modulo `A_{≤ j₀ - 1}`.
* `IsSteep l B e`: for `e : X ⊕ Fin M ≃ n`, the weight of the lowest `K`-type of `l` is `0` on `X`
  and decreases in `[-3 B, -B]` on the other coordinates, with alternating signs there.
* `IsLaplaceDatum` collects the hypotheses of Laplace's method on a map into `U(ε) × U(η)`.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

namespace IsPosition

/-- For a position `(v, i₀)`, the group `positionGroup ε v` of the `g` for which `g - 1` lowers the
flag of the columns of `v` is closed in `U(ε)`. -/
lemma isClosed_positionGroup (hP : IsPosition ε η d v i₀) :
    IsClosed (positionGroup ε v : Set (USign ε)) := by
  -- In coordinates `Z` along `v₁, …, v_d` the matrix of `g - 1` is `Z (g - 1) v`.
  obtain ⟨Z, -, hZ : Z * initCols v = 1⟩ := hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  let N (g : USign ε) : Matrix (Fin d) (Fin (d + 1)) ℂ := Z * (((g : Matrix n n ℂ) - 1) * v)
  have h_eq : (positionGroup ε v : Set (USign ε)) =
      {g : USign ε | ∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N g a b = 0} ∩
      {g : USign ε | ((g : Matrix n n ℂ) - 1) * v = initCols v * N g} := by
    refine Set.ext fun g ↦ ⟨?_, fun ⟨h_tri, h_mul⟩ ↦ ⟨_, N g, h_tri, h_mul, rfl⟩⟩
    rintro ⟨σ, N₀, h_tri, h_mul, -⟩
    obtain rfl : N₀ = N g := by
      simp only [N, h_mul, ← Matrix.mul_assoc Z (initCols v), hZ, Matrix.one_mul]
    exact ⟨h_tri, h_mul⟩
  simp only [h_eq, Set.ofPred_forall]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
    isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- Let `(v, i₀)` be a position: the `d + 1` columns of `v` are independent, their products for the
form of signs `ε` vanish except that the last has norm `±1`, `i₀` is an isometry of `(ℂ^m, η)` into
their orthogonal complement, and `card n = card m + 2 d + 1`. Every `y` in the unitary group
`U(η) = USign η` of the form of signs `η` is the image `i₀† g i₀` of an element `g` of
`positionGroup ε v` that acts by `y` on the image of `i₀` and fixes its orthogonal complement. -/
lemma exists_inducedHom_eq (hP : IsPosition ε η d v i₀) (y : USign η) :
    ∃ g : positionGroup ε v, hP.inducedHom g = y ∧
      (g : Matrix n n ℂ) - 1 = i₀ * ((y : Matrix m m ℂ) - 1) * formAdjoint ε η i₀ := by
  -- Extend `y` by the identity on the complement; the adjoint is the extension of `y⁻¹`.
  let A (z : USign η) : Matrix n n ℂ := 1 - i₀ * (1 - (z : Matrix m m ℂ)) * formAdjoint ε η i₀
  have h_cancel (M : Matrix m n ℂ) : formAdjoint ε η i₀ * (i₀ * M) = M := by
    simp [← Matrix.mul_assoc, hP.formAdjoint_mul_self]
  have h_sub : A y - 1 = i₀ * ((y : Matrix m m ℂ) - 1) * formAdjoint ε η i₀ := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul]
  have h_adj : formAdjoint ε ε (A y) = A y⁻¹ := by
    simp [A, formAdjoint_sub, formAdjoint_mul (η := η), formAdjoint_formAdjoint, formAdjoint_val,
      formAdjoint_one, Matrix.mul_assoc]
  have h_unitary : formAdjoint ε ε (A y) * A y = 1 := by
    have h_inv (M : Matrix m n ℂ) : (↑y⁻¹ : Matrix m m ℂ) * ((y : Matrix m m ℂ) * M) = M := by
      simp [← Matrix.mul_assoc]
    rw [h_adj]
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h_cancel, h_inv, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have h_lowers : LowersFlag d v (A y - 1) 0 :=
    ⟨0, by simp, by simp [h_sub, Matrix.mul_assoc, hP.formAdjoint_mul_vec], by simp⟩
  have h_induced : formAdjoint ε η i₀ * A y * i₀ = (y : Matrix m m ℂ) := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hP.formAdjoint_mul_self, h_cancel]
  exact ⟨⟨U.of IsHermitianInvolution.isUnit (A y) (isometry_of_formAdjoint_mul_self h_unitary), 0,
    h_lowers⟩, Subtype.ext (Units.ext h_induced), h_sub⟩

end IsPosition

/-- Let `(v, i₀)` be a stationary position for the parameters `l` and `k`, where `e` and `e'` place
the common coordinates `X` in `n` and `m`, and let `l` be steep: on `X` its sign is `+1` and its
weight is `0`, and on the other coordinates the signs alternate and the weight decreases strictly in
`[-3 B, -B]`. On `X` let `η = 1` and the weight of the lowest `K`-type of `k` vanish; let this
weight be nonnegative, and at most `3 B` unless `U(η)` is compact.

For `g` in the group `positionGroup ε v` let `g' = inducedHom g = i₀† g i₀`, and let `σ g` be
`positionSum g`, the sum over `j ≤ d` of the coefficient of `v_j` in `(g - 1) v_{j + 1}`. Then
`g ↦ (g, g')` and `φ = σ - conj σ` satisfy the hypotheses `IsLaplaceDatum` of Laplace's method:
`φ` is additive and imaginary and is the difference of the phases at `(g - 1, g' - 1)`, the traces
of `g - 1` and `g' - 1` agree, the conditions above on the weights hold, and the image of the map
contains `U(X)`, embedded diagonally. -/
theorem IsStationary.isLaplaceDatum [Fintype X] [DecidableEq X] {l : HCParam ε} {k : HCParam η}
    {M M' : ℕ} {e : X ⊕ Fin M ≃ n} {e' : X ⊕ Fin M' ≃ m} {B : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B) :
    IsLaplaceDatum l k ((positionGroup ε v).subtype.prod hP.inducedHom) (e' ∘ Sum.inl) B e
      fun g : positionGroup ε v ↦ positionSum g - conj (positionSum g) := by
  -- The sum is a homomorphism to the additive group of `ℂ`, so it sends inverses to negatives.
  have h_inv (g : positionGroup ε v) : positionSum g⁻¹ = -positionSum g :=
    (MonoidHom.mk' (Multiplicative.ofAdd ∘ positionSum) hP.positionSum_mul).map_inv g
  -- The adjoint of `g - 1` is `g⁻¹ - 1`, which lowers the flag with the opposite sum.
  have h_adj (g : positionGroup ε v) :
      LowersFlag d v (formAdjoint ε ε ((g : Matrix n n ℂ) - 1)) (-positionSum g) := by
    simpa [formAdjoint_sub_one, ← h_inv] using lowersFlag_positionSum g⁻¹
  refine
    { toIsSteep := h_steep
      phase_eq := fun g ↦ by
        rw [sub_eq_add_neg (positionSum g), ← map_neg]
        exact hP.phase_eq (lowersFlag_positionSum g) (hP.inducesOn g) (h_adj g)
      trace_eq := fun g ↦ hP.trace_eq (lowersFlag_positionSum g) (hP.inducesOn g) (h_adj g)
      phase_mul := fun g₁ g₂ ↦ by rw [hP.positionSum_mul, map_add, add_sub_add_comm]
      re_phase_eq_zero := fun g ↦ by simp
      sign_weight_right := fun x ↦ ⟨h_sign_inl x, h_weight_inl x⟩
      weight_nonneg_and_le := fun i i' ↦ ⟨h_weight_nonneg i, h_weight_le i i'⟩
      exists_diagonal := fun u hu ↦ ?_ }
  -- As `i₀ = 1` on `ℂ^X`, the copy of `U(η)` contains `U(X)`, embedded diagonally.
  obtain ⟨y, hy⟩ : ∃ y : USign η, (y : Matrix m m ℂ) - 1 =
      inclMatrix ℂ (e' ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e' ∘ Sum.inl))ᴴ :=
    exists_unitary_sub_one_eq_inclMatrix e' h_sign_inl (mem_unitaryGroup_iff'.1 hu)
  obtain ⟨g, rfl, hg⟩ := hP.exists_inducedHom_eq y
  have h_inc : i₀ * inclMatrix ℂ (e' ∘ Sum.inl) = inclMatrix ℂ (e ∘ Sum.inl) := by
    rw [mul_inclMatrix]
    ext i x
    simp [inclMatrix, hP.apply_inl, one_apply]
  have h_inc_adj : (inclMatrix ℂ (e' ∘ Sum.inl))ᴴ * formAdjoint ε η i₀ =
      (inclMatrix ℂ (e ∘ Sum.inl))ᴴ := by
    rw [← formAdjoint_inclMatrix (τ := e' ∘ Sum.inl) h_sign_inl, ← formAdjoint_mul, h_inc,
      formAdjoint_inclMatrix (τ := e ∘ Sum.inl) h_steep.sign_inl]
  refine ⟨g, Prod.ext ?_ hy⟩
  show (g : Matrix n n ℂ) - 1 =
    inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ
  rw [hg, hy, Matrix.mul_assoc, Matrix.mul_assoc, h_inc_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h_inc]

/-- **Lower bound for the period over the group of a position.** Let the integer vectors `l = 2 λ`
and `k = 2 λ'` be doubled Harish-Chandra parameters for `U(ε)` and `U(η)`. The weight of `l` is
`l.lowestKType = λ + ρ - 2 ρ_c`, the highest weight of the lowest `K`-type, and likewise for `k`.
Take a stationary position `(v, i₀)` of `U(η)` in `U(ε)`: the weight `μ` of `l`, as a diagonal
matrix, takes each of the first `d` columns of `v` to the next, `i₀† μ i₀` is the weight of `k`, and
`i₀` is the identity on the coordinates `X`, placed in `n` and `m` by `e` and `e'`. Let `l` be steep
with `B ≥ 1`. Let the weight of `k` vanish on `X`, where the signs are `+1`, be nonnegative, and be
at most `3 B` unless `U(η)` is compact. Let `L` bound the entries of `l` and `k`, let `β ≥ 10 ^ 12`
be at least `N + L`, where `N = card n + card m`, and let `h ≥ 10 ^ 30 (N² log β)³`. Let
`l.HasLargeGap h` hold: the entries of `l` are distinct, congruent to `card n - 1` mod 2, and
`|λ i - λ j| ≥ 500 (card n)³ + h` whenever `ε i ≠ ε j`. Let `k.HasLargeGap h` hold, the same
condition for `λ'`, `η` and `m`. Then `periodIntegrand` is integrable for every right invariant
measure `ν` on `positionGroup ε v` that is finite on compact sets, and the volume of the set of `g`
with operator norms `‖g‖, ‖i₀† g i₀‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of its
integral.

Here `positionGroup ε v` is the group of the `g` in `U(ε)` such that, for `j ≤ d + 1`, `g - 1` maps
the span of `v_1, …, v_j` into that of `v_1, …, v_{j - 1}`. -/
theorem IsStationary.integrable_periodIntegrand_and_measure_le [Fintype X] [DecidableEq X]
    [Nonempty n] [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    (ν : Measure (positionGroup ε v)) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] :
    Integrable (hP.periodIntegrand l k) ν ∧
    ν {g : positionGroup ε v |
        ‖(g : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖(hP.inducedHom g : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ g : positionGroup ε v, hP.periodIntegrand l k g ∂ν‖) := by
  let j : positionGroup ε v →* USign ε × USign η := (positionGroup ε v).subtype.prod hP.inducedHom
  have h_integrand_eq : hP.periodIntegrand l k = l.laplaceIntegrand k j
      fun g : positionGroup ε v ↦ positionSum g - conj (positionSum g) := by
    ext g
    simp [IsPosition.periodIntegrand, HCParam.laplaceIntegrand, j]
  have h_cont : Continuous fun g : positionGroup ε v ↦ (j g).2 := by
    simp only [continuous_U_iff_matrix, j, MonoidHom.prod_apply, IsPosition.inducedHom_val]
    fun_prop
  rw [h_integrand_eq]
  exact (hP.isLaplaceDatum h_steep h_sign_inl h_weight_inl h_weight_nonneg
    h_weight_le).laplace_method ν hP.isClosed_positionGroup.isProperMap_subtypeVal h_cont hl_gap
    hk_gap hB hl_le hk_le hβ h_card hh

/-- **The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a
stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns
`v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm
`±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common
coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes
`v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on
`X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in
`[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B`
unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of
the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by
at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the
entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and
`h ≥ 10 ^ 30 (N² log β)³`.

Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`.
Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of
the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let
`g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S`
that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most
`β ^ (20 N²)` times the norm of the integral of
`laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series
coefficients `c_l`, `c_k`. -/
theorem IsStationary.period_lower_bound_of_surjective [Fintype X] [DecidableEq X] [Nonempty n]
    [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    {S : Type} [Group S] [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S]
    (ν : Measure S) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    {j : S →* USign ε × USign η} {σ : S → ℂ} (h_proper : IsProperMap fun s : S ↦ (j s).1)
    (h_onto : ∀ g ∈ positionGroup ε v, ∃ s : S, (j s).1 = g)
    (h_lowers : ∀ s : S, LowersFlag d v (((j s).1 : Matrix n n ℂ) - 1) (σ s))
    (h_induces : ∀ s : S,
      InducesOn d v i₀ (((j s).1 : Matrix n n ℂ) - 1) (((j s).2 : Matrix m m ℂ) - 1)) :
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j (fun s : S ↦ σ s - conj (σ s)) s ∂ν‖) := by
  -- Apply the bound for `R = positionGroup ε v` to the image of `ν` under `f : s ↦ g`.
  let f : S →* positionGroup ε v :=
    ((MonoidHom.fst (USign ε) (USign η)).comp j).codRestrict _ fun s ↦ ⟨σ s, h_lowers s⟩
  have hf_val (s : S) : (f s : USign ε) = (j s).1 := rfl
  have hf : Measurable f := (h_proper.continuous.subtype_mk _).measurable
  have : (ν.map f).IsMulRightInvariant := ⟨fun g ↦ by
    obtain ⟨t, rfl⟩ : ∃ t : S, f t = g := (h_onto g g.prop).imp fun _ ↦ Subtype.ext
    conv_rhs => rw [← map_mul_right_eq_self ν t]
    simp (disch := fun_prop) only [Measure.map_map, Function.comp_def, map_mul]⟩
  have : IsFiniteMeasureOnCompacts (ν.map f) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hf hK.measurableSet, ← Set.preimage_image_eq K Subtype.val_injective]
    exact (h_proper.isCompact_preimage (hK.image continuous_subtype_val)).measure_lt_top⟩
  obtain ⟨h_int, h_vol⟩ := hP.integrable_periodIntegrand_and_measure_le h_steep hB h_sign_inl
    h_weight_inl
    h_weight_nonneg h_weight_le hl_gap hk_gap hl_le hk_le hβ h_card hh (ν.map f)
  -- The image `g'` in `U(η)` and the sum `σ` are determined by `g`.
  have h_snd (s : S) : hP.inducedHom (f s) = (j s).2 := hP.inducedHom_eq (h_induces s)
  have h_sum (s : S) : positionSum (f s) = σ s :=
    hP.lowersFlag_unique (lowersFlag_positionSum (f s)) (h_lowers s)
  have h_integrand (s : S) : hP.periodIntegrand l k (f s) =
      l.laplaceIntegrand k j (fun s : S ↦ σ s - conj (σ s)) s := by
    simp [IsPosition.periodIntegrand, HCParam.laplaceIntegrand, hf_val, h_snd, h_sum]
  rw [integral_map hf.aemeasurable h_int.aestronglyMeasurable] at h_vol
  simpa only [Set.preimage_ofPred_eq, hf_val, h_snd, h_integrand] using
    (Measure.le_map_apply hf.aemeasurable _).trans h_vol

end New.DiscreteSeries

end

/-! ## Restriction to `U(ε)` -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Average
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The group of the Bessel period at a real place

The group `R = U ⋊ H` at one real place, its Haar measure `du dh`, and the integral over `R` that
defines the Bessel function.

Here a shape `𝔰` gives the number of hyperbolic planes and the index set `κ` of the middle block,
`𝔰.G₁` is the unitary group of the hermitian space of that shape, `besselU` (the `U` of
`R = U ⋊ H`) is its block upper unitriangular subgroup, `H` is the image of the unitary group
`U(κ)` under `embedH`, and `besselS` is the Bessel subgroup generated by `besselU` and `H`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

noncomputable section

namespace New

open _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Filling

variable (𝔰 : Shape)

instance instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph : SecondCountableTopology 𝔰.besselGraph :=
  TopologicalSpace.Subtype.secondCountableTopology (SetLike.coe 𝔰.besselGraph)

instance instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure : 𝔰.besselGraphMeasure.IsOpenPosMeasure :=
  𝔰.besselGraphChart.continuous.isOpenPosMeasure_map 𝔰.besselGraphChart.surjective

/-- The measure `du dh` on `R` is finite on compact sets. -/
instance Shape.besselGraphMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure :=
  Measure.IsFiniteMeasureOnCompacts.map _ 𝔰.besselGraphChart

/-- The measure `du dh` on `R` (`besselGraphMeasure`) is invariant under right multiplication. -/
instance Shape.besselGraphMeasure_isMulRightInvariant :
    𝔰.besselGraphMeasure.IsMulRightInvariant := by
  -- Right multiplication by `h' u'` sends `(u, h)` to `(h'⁻¹ u h' u', h h')`, and conjugation by
  -- `h'⁻¹` preserves `du`.
  refine ⟨𝔰.besselGraphChart.surjective.forall.2 fun (u', h') ↦ ?_⟩
  let conj (u : (𝔰.middleGram (1 : ℂ)).besselU) : (𝔰.middleGram (1 : ℂ)).besselU :=
    ⟨embedH h'⁻¹ * u * (embedH h'⁻¹)⁻¹, (𝔰.embedH_conj_mem_besselU_iff h'⁻¹ _).2 u.2⟩
  have h_conj : MeasurePreserving conj 𝔰.besselHaar 𝔰.besselHaar :=
    measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
      (𝔰.embedH_mem_besselS h'⁻¹)
  have h_semiconj : Function.Semiconj 𝔰.besselGraphChart (Prod.map (conj · * u') (· * h'))
      (· * 𝔰.besselGraphChart (u', h')) :=
    fun q ↦ Subtype.ext (by simp [conj, mul_assoc])
  exact ((𝔰.besselGraphChart.measurable.measurePreserving _).of_semiconj
    ((h_conj.mul_right _ u').prod (measurePreserving_mul_right volume h')) h_semiconj
    (by fun_prop)).map_eq

/-- The measure `du dh` on `R` (`besselGraphMeasure`) is invariant under left multiplication. -/
instance Shape.besselGraphMeasure_isMulLeftInvariant :
    𝔰.besselGraphMeasure.IsMulLeftInvariant := by
  -- Left multiplication by `h' u'` sends `(u, h)` to `(c h * u, h' h)` with `c h = h⁻¹ u' h`: over
  -- each `h` this is a left translation of `U`.
  refine ⟨𝔰.besselGraphChart.surjective.forall.2 fun (u', h') ↦ ?_⟩
  let c (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (𝔰.middleGram (1 : ℂ)).besselU :=
    ⟨embedH k⁻¹ * u' * (embedH k⁻¹)⁻¹, (𝔰.embedH_conj_mem_besselU_iff k⁻¹ _).2 u'.2⟩
  have h_skew : MeasurePreserving (fun q ↦ (h' * q.1, c q.1 * q.2))
      (volume.prod 𝔰.besselHaar) (volume.prod 𝔰.besselHaar) :=
    (measurePreserving_mul_left volume h').skew_product (by fun_prop)
      (.of_forall fun k ↦ map_mul_left_eq_self _ (c k))
  have h_semiconj : Function.Semiconj 𝔰.besselGraphChart (fun q ↦ (c q.2 * q.1, h' * q.2))
      (𝔰.besselGraphChart (u', h') * ·) :=
    fun q ↦ Subtype.ext (by simp [c, mul_assoc])
  exact ((𝔰.besselGraphChart.measurable.measurePreserving _).of_semiconj
    (Measure.measurePreserving_swap.comp (h_skew.comp Measure.measurePreserving_swap)) h_semiconj
    (by fun_prop)).map_eq

instance instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure : 𝔰.besselGraphMeasure.IsHaarMeasure where

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.LargeFunction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems of discrete series type and a Bessel function large at a point

Given a unitary frame that diagonalises the form `New.Shape.J₁`,
`New.Filling.IsDiscreteSeriesBessel` ties an abstract Bessel system `New.BesselSystem` to a discrete
series parameter `l` and a weight `kw` of the subgroup `H = U(X₀)`. Let `𝖴` be the unipotent group
`New.Shape.Form.besselU` and let `R = 𝖴 H` be the Bessel group, realised as the subgroup
`New.Shape.besselGraph` of `G₁ × H`. There is a point `x` of bounded size at which the period of a
discrete series coefficient over `R` is large. For a parameter of large gap, the average of the
coefficient over `R` converges absolutely (`integrable_besselIntegrand`). It is a Bessel function
(`isBesselFunction_besselAverage`) that the kernel of the discrete series reproduces
(`convolve_besselAverage`).

## Main definitions and results

* `New.DiscreteSeries.UnitarySignFrame`: a unitary frame taking `J₁` to the diagonal matrix of signs
  `ε`.
* `New.Filling.IsDiscreteSeriesBessel`: the Bessel system has type `(l, kw)`.
* `New.DiscreteSeries.IsSteep.exists_stationary_point`: a point `x` of bounded length at which the
  period over `R` is large. It carries the stationary position of `U(X₀)` to the standard frame.

Notions from other files:
* `New.Shape.G₁`: the unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on X₀ = ℂ^κ, and one vector z with h(z, z) = −1. Its Gram matrix is
  `splitGram ϱ (middleGram κ 1)`, indexed by `New.Shape.BesselIndex`. Here n = ϱ + 1, k = |κ| and
  r is the dimension of the whole space.
* `New.Shape.besselGraph`: the Bessel group `R = 𝖴 H`, stored as the pairs of an element of G₁ and
  its image in H, with the measure `du dh`.
* `New.simpleRootSum`: the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
* `New.besselLength`: for y in G₁, the infimum of ‖s y‖ + 1 over s in R; it is the length of y.
* `New.HCParam.HasLargeGap l A`: for `l = 2λ` with N coordinates, the entries are distinct, of the
  parity of N − 1, and entries of `λ` at coordinates of opposite sign are 500 N³ + A apart or more.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work. See
`Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

noncomputable section

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Filling _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

namespace DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- For `s` in `besselGraph` (the group `R`), its first component `s.val.fst` lowers the flag of the
frame `e₁, …, e_ϱ, z`: `(s.val.fst - 1) * frameCols = isotropicCols * N` for some strictly
triangular `N`. Here `frameCols` has columns `e₁, …, e_ϱ, z` and `isotropicCols` has columns
`e₁, …, e_ϱ`. The sum of the entries `N a a.succ` is `simpleRootSum s.val.fst`. -/
lemma exists_sub_one_mul_frameCols_eq (s : 𝔰.besselGraph) :
    ∃ N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0) ∧
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
        𝔰.isotropicCols * N ∧
      ∑ a : Fin 𝔰.ϱ, N a a.succ = simpleRootSum s.val.fst := by
  -- Write `s = h u` with `u` in `𝖴`; the factor `h` fixes the frame, and `u` is unitriangular
  -- on it.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  refine ⟨(frameMatrix u - 1).submatrix castSucc id,
    fun a b hab ↦ sub_eq_zero.2 (frameMatrix_unitriangular hu _ _ hab), ?_, ?_⟩
  · simp [← Matrix.ext_iff, mul_apply, apply_inr_of_mem_besselU hu, frameMatrix, inclMatrix,
      val_toBesselH_apply_coe, forall_fin_succ', Matrix.one_apply]
  · simp [mul_apply, simpleRootSum, frameMatrix, val_toBesselH_apply_coe, Matrix.one_apply,
      ne_of_lt]

/-- An element `s` of `besselGraph` (the group `R`) acts on `X₀`, the span of the columns of
`definiteCols`, by its image `s.val.snd` in `H`, modulo the span of `e₁, …, e_ϱ` (the columns of
`isotropicCols`). -/
lemma exists_sub_one_mul_definiteCols_eq (s : 𝔰.besselGraph) :
    ∃ C : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ,
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.definiteCols =
        𝔰.definiteCols * ((s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1) + 𝔰.isotropicCols * C := by
  -- Write `s = h u`; the matrix `C` is the block of `u` from `X₀` to `e₁, …, e_ϱ`.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  use (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ).submatrix Sum.inl 𝔰.indexX₀
  simp [← Matrix.ext_iff, mul_apply, apply_inr_of_mem_besselU hu, inclMatrix,
    val_toBesselH_apply_coe, Matrix.one_apply]

/-- Let `g` in `G₁` lower the flag of the frame `e₁, …, e_ϱ, z`. That is, `g - 1` maps the frame
into the span of `e₁, …, e_ϱ` by a strictly triangular matrix `N`. Then `g` is the first component
`s.val.fst` of some `s` in `besselGraph` (the group `R`). -/
lemma exists_besselGraph_fst_eq {g : 𝔰.G₁} {N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ}
    (hN_tri : ∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0)
    (hN : ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols = 𝔰.isotropicCols * N) :
    ∃ s : 𝔰.besselGraph, s.val.fst = g := by
  have h_mem : g ∈ besselS := by
    refine mem_besselS_iff_frameImage.2 fun i b hb ↦ sub_eq_zero.1 ?_
    have h_entry : (𝔰.isotropicCols * N) i b = 0 := by
      rcases i with a | i
      · simpa [inclMatrix, mul_apply, Matrix.one_apply] using hN_tri a b hb
      · simp [inclMatrix, mul_apply]
    rwa [← hN, mul_inclMatrix] at h_entry
  obtain ⟨u, hu, h, rfl⟩ := exists_besselU_mul_toBesselH h_mem isUnit_one
  exact ⟨⟨(u * embedH h, h), by simpa [Shape.mem_besselGraph_iff_mul_inv_mem] using hu⟩, rfl⟩

variable [p : UnitarySignFrame 𝔰 ε]

/-- The map `s ↦ (x⁻¹ s x, h)`, where `h` is the image of `s` in `H` and `x⁻¹ s x` is written in the
frame of signs `ε`. -/
def besselPairHom (x : 𝔰.G₁) : 𝔰.besselGraph →* USign ε × USign (1 : 𝔰.κ → ℤˣ) :=
  .domRestrict (.prodMap (.comp (frameEquiv (ε := ε)) (MulAut.conj x⁻¹).toMonoidHom)
    (inclusion (by simp [USign]))) 𝔰.besselGraph

/-- The first entry of `subOnePair (besselPairHom x) s`, the first component minus one, is the
conjugate of `s - 1` by `x p`, where `p` is the frame of signs `ε`. -/
lemma subOnePair_besselPairHom_fst (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom x) s).fst =
      (x.val * p.matrix)⁻¹.val * ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix).val := by
  simp [besselPairHom, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]

/-- The second component of `besselPairHom x s` has the matrix of the image of `s` in `H`. -/
lemma besselPairHom_snd_val (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    ((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ) = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) := by
  simp [besselPairHom]

/-- The second entry of `subOnePair (besselPairHom x) s` is the image of `s` in `H`, minus one. -/
lemma subOnePair_besselPairHom_snd (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom (ε := ε) x) s).snd = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1 := by
  simp [besselPairHom_snd_val]

variable {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ} {i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ}

/-- The unitary frame `p` takes a vector with entries of modulus at most `M` to one of length at
most `√r M`, where `r` is the dimension. -/
lemma norm_frame_mulVec_le {M : ℝ} (hM : 0 ≤ M) {w : 𝔰.BesselIndex → ℂ}
    (hw : ∀ i : 𝔰.BesselIndex, ‖w i‖ ≤ M) :
    ‖WithLp.toLp 2 (p.matrix.val *ᵥ w)‖ ≤ √𝔰.r * M := by
  have h_sum : ∑ i : 𝔰.BesselIndex, ‖w i‖ ^ 2 ≤ 𝔰.r * M ^ 2 := by
    simpa using sum_le_card_nsmul univ _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  refine (l2_opNorm_mulVec p.matrix.val (WithLp.toLp 2 w)).trans ?_
  grw [CStarRing.norm_of_mem_unitary p.mem_unitary, one_mul, EuclideanSpace.norm_eq, h_sum,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]

/-- Take a position (`IsPosition`) of `H = U(X₀)` in `U(ε)`: independent vectors `v₁, …, v_n` (the
columns of `v`) whose products for the form `signMatrix ε` vanish except that of `v_n` with itself,
and an isometry `i₀` of `X₀` into their orthogonal complement. Let `v_n` have norm `-1`. Let
`w 0 = v₁, …, w (n - 1) = v_n` continue to a sequence such that `w 0, …, w (2 n - 2)` have entries
of modulus at most `M ≥ 1`, and the product of `w a` and `w b` is `0` for `a + b < 2 n - 2` and `-1`
for `a + b = 2 n - 2`. Then there is an `x` in `G₁` such that `x p`, where `p` is the frame of signs
`ε`, takes `i₀` to the inclusion of `X₀` and `v₁, …, v_n` to `e₁, …, e_ϱ, z`, and such that
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in the Bessel group, is at most `8 n √r M`. -/
lemma IsPosition.exists_mul_eq_frameCols_and_besselLength_le (hP : IsPosition ε 1 𝔰.ϱ v i₀)
    (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1) {M : ℝ} (hM : 1 ≤ M)
    {w : ℕ → 𝔰.BesselIndex → ℂ} (hw : ∀ a : Fin (𝔰.ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * 𝔰.ϱ, ∀ i : 𝔰.BesselIndex, ‖w a i‖ ≤ M)
    (hw_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      star (w a) ⬝ᵥ signMatrix ε *ᵥ w b = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols ∧
      besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M) := by
  -- The columns of `i₀` and `v₁, …, v_n` have the Gram matrix of the basis of `X₀` and the frame.
  have h_entry (a b : Fin (𝔰.ϱ + 1)) :
      (vᴴ * signMatrix ε * v) a b = if a = last 𝔰.ϱ ∧ b = last 𝔰.ϱ then -1 else 0 := by
    split_ifs with hab
    · rw [hab.1, hab.2, h_norm]
    · exact hP.gram_eq_zero a b (not_and_or.1 hab)
  have h_frame : vᴴ * signMatrix ε * v = 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols := by
    simp_rw [← Matrix.ext_iff, h_entry]
    simp [mul_apply, inclMatrix, splitGram, middleGram, forall_fin_succ', Matrix.one_apply]
  have h_gram : (p.matrix.val * fromCols i₀ v)ᴴ * 𝔰.J₁ * (p.matrix.val * fromCols i₀ v) =
      (fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ * 𝔰.J₁ * fromCols 𝔰.definiteCols 𝔰.frameCols := by
    rw [gram_mul, p.gram_eq]
    simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols]
    rw [hP.isometry, hP.orthogonal, hP.vec_orthogonal, h_frame]
    simp [← Matrix.ext_iff, mul_apply, inclMatrix, splitGram, middleGram, forall_fin_succ',
      Matrix.one_apply]
  -- Both families are independent, so Witt's theorem gives `x`.
  have h_indep : HasLeftInv (p.matrix.val * fromCols i₀ v) := by
    obtain ⟨Z, hZ⟩ := hP.hasLeftInv
    exact ⟨Z * p.matrix⁻¹.val, by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ p.matrix.val, Units.inv_mul, Matrix.one_mul, hZ]⟩
  have h_indep' : HasLeftInv (fromCols 𝔰.definiteCols 𝔰.frameCols) :=
    ⟨(fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ, by
      simp [← Matrix.ext_iff, mul_apply, inclMatrix, Matrix.one_apply, forall_fin_succ', eq_comm]⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝔰.G₁,
      x.val.val * (p.matrix.val * fromCols i₀ v) = fromCols 𝔰.definiteCols 𝔰.frameCols :=
    witt ⟨Complex.I, by simp⟩ isHermitian.eq IsHermitianInvolution.isUnit h_indep h_indep' h_gram
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_fromCols, fromCols_ext_iff] at hx
  obtain ⟨hx_isometry, hx_frame⟩ := hx
  refine ⟨x, hx_isometry, hx_frame, ?_⟩
  -- For `a ≤ 2 n - 2` the vectors `p (w a)` have length at most `√r M`, and their products for
  -- `J₁` are those of the `w a` for `signMatrix ε`.
  have h_vec (a : Fin (𝔰.ϱ + 1)) : frameVector x a = WithLp.toLp 2 (p.matrix.val *ᵥ w a) := by
    have h_inv : x⁻¹.val.val * 𝔰.frameCols = p.matrix.val * v := by
      simp [← hx_frame, ← Matrix.mul_assoc]
    ext i
    rw [hw]
    exact (congrFun₂ (mul_inclMatrix x⁻¹.val.val 𝔰.besselFrame) i a).symm.trans
      (congrFun₂ h_inv i a)
  have h_form (a b : ℕ) (hab : a + b ≤ 2 * 𝔰.ϱ) :
      star (p.matrix.val *ᵥ w a) ⬝ᵥ 𝔰.J₁ *ᵥ (p.matrix.val *ᵥ w b) =
        if a + b = 2 * 𝔰.ϱ then -1 else 0 := by
    rw [← hw_dual a b hab, ← p.gram_eq, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (star (w a)), ← star_mulVec]
  have h_rank : 1 ≤ √(𝔰.r : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  exact_mod_cast besselLength_le_of_dual x (one_le_mul_of_one_le_of_one_le h_rank hM)
    (fun a : ℕ ↦ WithLp.toLp 2 (p.matrix.val *ᵥ w a)) h_vec
    (fun a ha ↦ norm_frame_mulVec_le (zero_le_one.trans hM) (hw_le a ha))
    fun a b hab ↦ (dotProduct_comm _ _).trans (h_form a b hab)

section Point

variable {x : 𝔰.G₁}

/-- If `x p` takes the columns of `v` to the frame, then its first ϱ columns `initCols v` are the
images of `e₁, …, e_ϱ`, the columns of `isotropicCols`, under the inverse of `x p`. -/
lemma initCols_eq_of_frame (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    initCols v = (x.val * p.matrix)⁻¹.val * 𝔰.isotropicCols := by
  have h_isotropic : (x.val * p.matrix).val * initCols v = 𝔰.isotropicCols := by
    ext i a
    calc ((x.val * p.matrix).val * initCols v) i a
      _ = ((x.val * p.matrix).val * v) i a.castSucc := rfl
      _ = 𝔰.frameCols i a.castSucc := congrFun₂ h_frame i a.castSucc
      _ = 𝔰.isotropicCols i a := by simp [inclMatrix, Matrix.one_apply]
  rw [← h_isotropic, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- At a point `x` such that `x p` sends the columns `v₁, …, v_{ϱ+1}` of `v` to the frame
`frameCols`, `x⁻¹ s x - 1` lowers the flag of the `v_j` (`LowersFlag`: it maps the span of the first
`j` into that of the first `j - 1`). The sum of the coefficients of `v_j` in the image of `v_{j+1}`
is `simpleRootSum` of the `G₁` component of `s`. -/
lemma lowersFlag_besselPairHom (s : 𝔰.besselGraph)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    LowersFlag 𝔰.ϱ v (subOnePair (besselPairHom x) s).fst (simpleRootSum s.val.fst) := by
  obtain ⟨N, hN, h_eq, h_sum⟩ := exists_sub_one_mul_frameCols_eq s
  refine ⟨N, hN, ?_, h_sum⟩
  rw [subOnePair_besselPairHom_fst, Matrix.mul_assoc, h_frame, Matrix.mul_assoc, h_eq,
    initCols_eq_of_frame h_frame, Matrix.mul_assoc]

/-- Take a point `x` such that `x p` takes `i₀` to `definiteCols` and takes the columns of `v` to
`frameCols`. Then every `s` in `besselGraph` (the group `R`) satisfies `InducesOn` for the two
components of `subOnePair (besselPairHom x) s`. That is, `x⁻¹ s x` acts by the image of `s` in `H`
on the image of `i₀`, modulo the span of `v₁, …, v_ϱ`. -/
lemma inducesOn_besselPairHom (s : 𝔰.besselGraph)
    (h_isometry : (x.val * p.matrix).val * i₀ = 𝔰.definiteCols)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    InducesOn 𝔰.ϱ v i₀ (subOnePair (besselPairHom x) s).fst
      (subOnePair (besselPairHom (ε := ε) x) s).snd := by
  have h_inv : (x.val * p.matrix)⁻¹.val * 𝔰.definiteCols = i₀ := by
    rw [← h_isometry, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨C, hC⟩ := exists_sub_one_mul_definiteCols_eq s
  refine ⟨C, ?_⟩
  rw [subOnePair_besselPairHom_fst, subOnePair_besselPairHom_snd, Matrix.mul_assoc, h_isometry,
    Matrix.mul_assoc, hC, initCols_eq_of_frame h_frame, Matrix.mul_add, ← Matrix.mul_assoc, h_inv,
    Matrix.mul_assoc]

/-- Let `x` be in `G₁` and `p.matrix` the unitary matrix of `UnitarySignFrame`, with
`p.matrixᴴ J₁ p.matrix = diag(ε)`. Suppose `x * p.matrix` takes the columns of `v` to `frameCols`,
the frame `e₁, …, e_ϱ, z`. Let `g` be in `positionGroup ε v`: the `g` in `USign ε` such that `g - 1`
maps the span of the first `j` columns of `v` into the span of the first `j - 1`, for the `j` up to
a fixed bound. Then `g` is the first component `x⁻¹ s x` of `besselPairHom x s` for some `s` in
`besselGraph` (the group `R`). -/
lemma exists_besselPairHom_fst_eq (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) :
    ∃ s : 𝔰.besselGraph, (besselPairHom x s).fst = g := by
  -- Write `g` as `x⁻¹ g₁ x` in the frame of signs; then `g₁` lowers the flag of the frame.
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : 𝔰.G₁, frameEquiv (x⁻¹ * g₁ * x) = g :=
    ⟨x * frameEquiv.symm g * x⁻¹, by simp [mul_assoc]⟩
  have h_conj : (g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1 =
      (x.val * p.matrix).val * ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix)⁻¹.val := by
    simp [← hg₁, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]
  obtain ⟨σ, N, hN_tri, hN, -⟩ := hg
  have h_lowers : ((g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
      𝔰.isotropicCols * N := by
    rw [h_conj, ← h_frame, ← Matrix.mul_assoc, Units.inv_mul_cancel_right, Matrix.mul_assoc, hN,
      initCols_eq_of_frame h_frame, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  obtain ⟨s, hs⟩ : ∃ s : 𝔰.besselGraph, s.val.fst = g₁ := exists_besselGraph_fst_eq hN_tri h_lowers
  exact ⟨s, by simp [besselPairHom, hs, ← hg₁]⟩

end Point

/-- The bound `8 n √r M` of `IsPosition.exists_mul_eq_frameCols_and_besselLength_le` at
`M = (3 B + a) ^ (2 n)` is at most `b ^ (5 n)` when `1 ≤ B`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`. -/
lemma mul_sqrt_mul_pow_le_pow {B b : ℝ} {a : ℕ} (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) :
    8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) ≤ b ^ (5 * 𝔰.n) := by
  have hr : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 Fintype.card_pos
  have hb_one : 1 ≤ b := by nlinarith [Nat.one_le_cast (α := ℝ).2 (Nat.le_add_left 1 𝔰.ϱ)]
  calc _ ≤ 8 * 𝔰.n * (𝔰.r * (b ^ 2) ^ (2 * 𝔰.ϱ + 2)) := by
        gcongr
        exact Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ hr two_ne_zero⟩
    _ = 8 * 𝔰.n * 𝔰.r * b ^ (4 * (𝔰.ϱ + 1)) := by ring
    _ ≤ b * b ^ (4 * (𝔰.ϱ + 1)) := by gcongr
    _ ≤ b ^ (5 * 𝔰.n) := (pow_succ' b _).ge.trans (pow_le_pow_right₀ hb_one (by lia))

end DiscreteSeries

end New

/-! ## The Bessel integral -/

namespace New.DiscreteSeries

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Complex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ENNReal _root_.GRHReadable.New.HCParam _root_.InnerProductSpace _root_.ContinuousLinearMap

variable {𝔰 : Shape} {I : Type*} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [UnitarySignFrame 𝔰 ε]

variable (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- The volume of the set of `s` in `R` with `‖x⁻¹ s x - 1‖ ≤ 1`, the matrix `x⁻¹ s x` being written
in the frame of signs `ε` (the first component of `besselPairHom x s`). -/
noncomputable def besselBallVolume : ℝ≥0∞ :=
  𝔰.besselGraphMeasure {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1‖ ≤ 1}

variable {l rep v} {excess : ℕ}

/-- If `l` has the gap `500 r ^ 3 + excess` (`HasLargeGap`), its coefficient `c_λ`, which is
`l.dsCoeffInFrame`, satisfies `|c_λ(g)| ≤ (2 / ‖g‖) ^ (j + 9 r ^ 2)` for `j ≤ excess`, the norm
being read in the frame of signs `ε`. -/
lemma norm_dsCoeffInFrame_le (h_gap : l.HasLargeGap excess) {j : ℕ} (hj : j ≤ excess) (g : 𝔰.G₁) :
    ‖l.dsCoeffInFrame g‖ ≤
      (2 / ‖(frameEquiv (ε := ε) g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^
        (j + 9 * 𝔰.r ^ 2) := by
  have h_sq : 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 := pow_le_pow_right₀ Fintype.card_pos (by lia)
  have h_exponent : j + 9 * 𝔰.r ^ 2 ≤ gapThreshold 𝔰.BesselIndex excess := by grind
  exact norm_dsCoeff_le_pow h_gap (mod_cast h_exponent) _

/-- For a continuous representation `rep`, the integrand `besselIntegrand l rep x v y s`, which is
`c_λ(x⁻¹ s y) π(s)⁻¹ v` with `c_λ = l.dsCoeffInFrame`, is jointly continuous in `y` and `s`. -/
lemma continuous_besselIntegrand (h_cont : Continuous rep) :
    Continuous (besselIntegrand l rep x v).uncurry := by
  change Continuous fun q : 𝔰.G₁ × 𝔰.besselGraph ↦
    l.dsCoeffInFrame (x⁻¹ * (q.snd.val.fst * q.fst)) •
      wave (-simpleRootSum q.snd.val.fst) • WithLp.toLp 2 ((rep q.snd.val.snd⁻¹).val *ᵥ v.ofLp)
  fun_prop [simpleRootSum, wave]

/-- For a unit vector `v`, the norm of the integrand `c_λ(x⁻¹ s y) π(s)⁻¹ v` is `|c_λ(x⁻¹ s y)|`,
as `π` is unitary. -/
lemma enorm_besselIntegrand (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) (s : 𝔰.besselGraph) :
    ‖besselIntegrand l rep x v y s‖ₑ = ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ := by
  simp [besselIntegrand, ← ofReal_norm, norm_smul, hv_norm, Unitary.norm_map]

/-- For a unit vector `v`, the norm of `besselAverage l rep x v y` is at most the integral of
`|c_λ(x⁻¹ s y)|` over `s` in `R`, where `c_λ = l.dsCoeffInFrame`. -/
lemma enorm_besselAverage_le (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) :
    ‖besselAverage l rep x v y‖ₑ ≤
      ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
        ∂𝔰.besselGraphMeasure := by
  simp_rw [← enorm_besselIntegrand (rep := rep) x hv_norm]
  exact enorm_integral_le_lintegral_enorm _

end New.DiscreteSeries

end
end GRHReadable
end


