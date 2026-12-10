-- Prove2me | Definitions.hex_83.hex_ea.Def_GRHReadableT093
-- name    : GRHReadableT093
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:29:33.204917+00:00
-- url     : https://prove2.me/theorems/83ea1ddf-d809-5bde-96ff-fcfbaadd9549
-- title:
--   Definitions bundle GRHReadableT093 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 89 declarations of that development: 15 definitions, 2 inductive types or structures, 3 instances and 69 theorems. The definitions and types are `GRHReadable.New.CMLattice.insepDegree`, `GRHReadable.New.CMLattice.reducedOrder`, `GRHReadable.New.CoeffRing.toIntQpBar`, `GRHReadable.New.FockDualPair.Layer`, `GRHReadable.New.FockDualPair.layerCol`, `GRHReadable.New.FockDualPair.layerRow`, `GRHReadable.New.IsCuspKernel`, `GRHReadable.New.IsLayering`, `GRHReadable.New.boxes`, `GRHReadable.New.integratedRep`, `GRHReadable.New.partnerExponents`, `GRHReadable.New.piPrime`, `GRHReadable.New.piPrimeInt`, `GRHReadable.New.piPrimeValuation`, `GRHReadable.New.schurJet`, `GRHReadable.New.varpiValuation`, `GRHReadable.New.weylGauge`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.Adelic.Landherr`, `Lib.CM.FormalGroup.InseparableDegree`, `Lib.CM.FormalGroup.PrimeNotation`, `Lib.CM.Integrality.LogTheta`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.ModelFunction`, `Lib.DiscreteSeries.Rigidity.KernelFixes`, `Lib.DiscreteSeries.Theta.LocalCorrespondence`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.General.NumberTheory.CoefficientInclusion`, `Lib.General.NumberTheory.PadicLimitsValuation`, `Lib.Weil.Construction.ThetaJets`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.MixedModel.NamedData`, `New.Derivatives.Divisibility.NormalForm`.
--
--   **Imports.** It imports the bundles `GRHReadableT076`, `GRHReadableT077`, `GRHReadableT078` and `GRHReadableT079` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111`, `GRHReadableT112`, `GRHReadableT115`, `GRHReadableT116`, `GRHReadableT117`, `GRHReadableT122` and `GRHReadableT125`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_0c.hex_4d.Def_GRHReadableT079

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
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

section SchurOrthogonality

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.GlModule _root_.InnerProductSpace _root_.Real _root_.Matrix.Norms.L2Operator _root_.Submodule _root_.MeasureTheory.Lp _root_.Real.Lp _root_.MeasureTheory.Lp.simpleFunc _root_.MeasureTheory.MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

/-! ### The module generated by `c_λ` -/

/-! ### Smearing -/

variable [Nonempty n]

namespace HCParam.HasLargeGap

/-! ### Decay, integrability and the product formula -/

/-- Let `l = 2λ` be a parameter for the signs `ε` with gap `500 n³ + A` (`HasLargeGap`), and let
`C ≤ A + 1` be a natural number. Then `g ↦ e_λ g * ‖g‖ ^ C` is integrable on the unitary group
`U(diag ε)`. Here `e_λ = deg_λ · conj c_λ` is `New.HCParam.dsKernel` and `‖g‖` is the operator
norm. -/
theorem integrable_dsKernel_mul_norm_pow (hg : l.HasLargeGap A) (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ l.dsKernel g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by
  -- `conj (l.dsCoeff g)` is `(-l).dsCoeff g`, the generator of the module for the parameter `-l`
  simpa [dsKernel, mul_assoc] using (integrable_mul_norm_pow hg.neg dsGenerator C hC).const_mul
    l.formalDegree

/-- Schur orthogonality: for n ≥ 1, `l = 2λ` a parameter for ε of gap 500n³+A, and x, a in U(diag
ε), deg_λ ∫ c_λ(xya) conj(c_λ(y)) dy = c_λ(x)c_λ(a). Here c_λ is `dsCoeff`, dy is the Haar measure
`volume` on U(diag ε), and deg_λ is the formal degree, the reciprocal of ∫ |c_λ|² dy. -/
theorem _root_.GRHReadable.New.dsCoeff_schur_orthogonality (hg : l.HasLargeGap A) (x a : USign ε) :
    l.formalDegree * ∫ y : USign ε, l.dsCoeff (x * y * a :) * conj (l.dsCoeff y) =
      l.dsCoeff x * l.dsCoeff a := by
  -- `integral_mul_dsCoeff_translate` for the weight `g ↦ c_λ(g⁻¹) = conj (c_λ(g))`
  have h_left (x a : USign ε) : ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (x * g * a :) =
      l.dsCoeff x * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (g * a :) :=
    integral_mul_dsCoeff_translate hg (hg.integrable l.dsGenerator).comp_inv
      (by simpa using (integral_conj_weightMinors_lowestKType_mul_dsCoeff hg ·⁻¹ 1)) x a
  -- substitute `g ↦ a⁻¹ / g` in `h_left a 1` to move `a` from the left to the right
  have h_right : ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (g * a :) =
      l.dsCoeff a * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff g := by
    simpa [div_eq_mul_inv, mul_comm] using (integral_div_left_eq_self _ _ a⁻¹).trans (h_left a 1)
  have h_norm : l.formalDegree * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff g = 1 := by
    simp_rw [dsCoeff_inv hg, conj_mul', ← ofReal_pow, integral_complex_ofReal]
    simpa [formalDegree] using mul_inv_cancel₀ (ofReal_ne_zero.2 (formalDegree_pos hg).ne')
  simp_rw [mul_comm _ (conj _), ← dsCoeff_inv hg, h_left, h_right]
  linear_combination l.dsCoeff x * l.dsCoeff a * h_norm

/-! ### The model in `L²` -/

end HCParam.HasLargeGap

end New

end SchurOrthogonality

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.KernelFixes
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ

The file studies the function `e_λ = New.HCParam.dsKernel l = deg_λ · conj c_λ` on `U(diag ε)`,
where `l = 2λ`, and the operator `π(f) = New.integratedRep π f = ∫ f(g) π(g) dg`. In the main
results `λ` has gap `500 n³ + A` (`New.HCParam.HasLargeGap`), `π` has growth `‖g‖ ^ A` and an
invariant positive definite sesquilinear form `B` on `X` (`New.IsUnitaryRep`), and the `gl n`-module
`ρ` on a complex space `M` is its derivative along a linear map `ι : M → X` (`New.IsDerivedAction`).

* `New.coeff_eq_dsCoeff_of_isKHighest` (rigidity): a `K`-highest vector `x` of weight
  `Λ = New.HCParam.lowestKType l` with Casimir value at least
  `κ_λ = New.HCParam.casimirValue l = |λ|² − |ρ|²` (ρ here the half-sum of positive roots) has the
  matrix coefficient `B x (π g x) = B x x c_λ(g)`.
* `New.integratedRep_fix_of_isKHighest`: if `‖g‖ ^ A f` is integrable and `f * e_λ = e_λ`, then
  `π(f)` fixes such a vector.
* `New.exists_integration_by_parts`, `New.integratedRep_dsKernel_casimir`: integration by parts, and
  `π(e_λ) Ω = κ_λ π(e_λ)`.
* `New.re_integratedRep_dsKernel_pos`, `New.integratedRep_eq_zero_of_notMem_rootCone`: a condition
  under which `π(e_λ)` does not kill a vector, and one under which it does.
* `New.HCParam.HasLargeGap.isIdempotentKernel_dsKernel`,
  `New.HCParam.HasLargeGap.exists_bump_conv_dsKernel`: `e_λ` is a minimal idempotent, reproduced by
  a bump function.

`ρ.casimirK 1` is the Casimir operator `Ω = ∑ E_ab E_ba` of all of `gl n` (all signs equal).

Notions from other files:
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.
* `New.HCParam.dsCoeff`, `New.HCParam.DsModule`: The function c_λ, and the module U(𝔤)c_λ it
  generates under right derivatives (action `New.HCParam.dsAction`, generator
  `New.HCParam.dsGenerator`).
* `New.weightMinors`, `New.HCParam.kTypeNormSq`: The coefficient m_ν of a highest vector of weight ν
  (a product of principal minors), and ∫_K |m_ν|².
* `New.HCParam.rootCone`: The cone of the positive roots for the order given by l.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.Theta.LocalCorrespondence` and `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for
sources.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New.GlModule _root_.Submodule _root_.WithLp _root_.GRHReadable.New.HCParam

-- `n` indexes the signs `ε`, `π` is a representation of `U(diag ε)` on `X`, and `f` is a function
-- on `U(diag ε)`
variable {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {A : ℕ} {X : Type*} {l : HCParam (n := n) ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

/-- For `l = 2λ` a parameter of some gap `h` (`New.HCParam.HasGap`),
`conj ((-l).dsKernel x) = l.dsKernel x` for every `x` in `U(diag ε)`. That is, `conj(e_{−λ}) = e_λ`
for the kernel `e_λ = deg_λ · conj(c_λ)` given by `dsKernel`. -/
lemma conj_dsKernel_neg {h : ℕ} (hg : l.HasGap h) (x : USign ε) :
    conj ((-l).dsKernel x) = l.dsKernel x := by
  simp [formalDegree, dsKernel, RingHom.map_mul]

/-! ### The operator `π(f)` -/

/-- For a representation π of U(diag ε) by bounded operators and a function f, the operator π(f)
with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists. -/
noncomputable def integratedRep : X →L[ℂ] X := strongIntegral volume fun g ↦ f g • π g

variable {π f} [Nonempty n]
  {M Y W : Type*} [AddCommGroup M] [Module ℂ M]
  {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : M →ₗ[ℂ] X} {v : M} {c : ℝ} {ρ : GlModule n M}
  (hu : IsUnitaryRep A π B) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)

attribute [local fun_prop] IsUnitaryRep.continuous

/-- If `π` is a representation as in `New.IsUnitaryRep` of growth exponent `A` and
`g ↦ f g * ‖g‖ ^ A` is integrable on `U(diag ε)`, then so is each `g ↦ f g • π g x`. -/
theorem integrable_smul_rep (hu : IsUnitaryRep A π B)
    (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A) (x : X) :
    Integrable fun g : USign ε ↦ f g • π g x := by
  -- the integrable function `f g * ‖g‖ ^ A` times the bounded function `‖g‖ ^ (-A) • π g x`
  obtain ⟨c, hc⟩ := hu.growth
  have bound (g : USign ε) : ‖(‖g.val.val‖ ^ A : ℂ)⁻¹ • π g x‖ ≤ c * ‖x‖ := by
    grw [norm_smul, (π g).le_opNorm, hc]
    simp [field]
  simpa [Pi.smul_def', smul_smul] using hf.smul_bdd _ (by fun_prop) (.of_forall bound)

variable [CompleteSpace X]

include hu hf in
/-- If `g ↦ f g * ‖g‖ ^ A` is integrable and `π` is as in `New.IsUnitaryRep` with exponent `A`, then
a continuous linear map `T` takes `π(f) x` to the integral of `g ↦ f g • T (π g x)`. -/
theorem map_integratedRep (T : X →L[ℂ] Y) (x : X) :
    T (integratedRep π f x) = ∫ g : USign ε, f g • T (π g x) := by
  simp [integratedRep, ← T.integral_comp_comm, integrable_smul_rep hu hf, strongIntegral_apply]

/-! ### The kernel `e_λ`, its bump function, and the operator `π(e_λ)` -/

/-- For n ≥ 1 (`Nonempty n`) and a doubled parameter l = 2λ for the signs ε with gap 500n³+A
(`HasLargeGap`), the function `l.dsKernel` on U(diag ε), e_λ(g) = deg_λ·conj(c_λ(g)), is an
idempotent kernel in the sense of `New.IsIdempotentKernel`. That is, it is continuous and
integrable, e(g⁻¹) = conj e(g), e(1) ≠ 0, and ∫ e(z) e(x⁻¹z⁻¹y) dz = e(x⁻¹) e(y)/e(1). -/
theorem HCParam.HasLargeGap.isIdempotentKernel_dsKernel (hg : l.HasLargeGap A) :
    IsIdempotentKernel l.dsKernel where
  continuous := by fun_prop
  integrable := by simpa using hg.integrable_dsKernel_mul_norm_pow 0 (Nat.zero_le _)
  apply_inv g := by simp [↓dsCoeff_inv, dsKernel, RingHom.map_mul]
  apply_one_ne_zero := by simp [dsKernel, ne_of_gt]
  convolution_eq x y := by
    -- the integrand is that of Schur orthogonality for `dsCoeff`, times `l.formalDegree ^ 2`
    have h_schur : l.formalDegree * ∫ z : USign ε, l.dsCoeff ↑(y⁻¹ * z * x) * conj (l.dsCoeff z) =
        l.dsCoeff ↑y⁻¹ * l.dsCoeff x :=
      dsCoeff_schur_orthogonality hg y⁻¹ x
    have h_integrand (z : USign ε) : l.dsKernel z * l.dsKernel ((z * x)⁻¹ * y) = l.formalDegree *
        (l.formalDegree * (l.dsCoeff ↑(y⁻¹ * z * x) * conj (l.dsCoeff z))) := by
      simp [dsKernel, ↓← dsCoeff_inv, mul_comm, mul_left_comm, mul_assoc]
    have h_value : l.dsKernel x⁻¹ / l.dsKernel 1 * l.dsKernel y =
        l.formalDegree * (l.dsCoeff ↑y⁻¹ * l.dsCoeff x) := by
      simp [dsKernel, ↓dsCoeff_inv, ne_of_gt]
      ring
    simp only [h_integrand, integral_const_mul, h_schur, h_value]

/-- For `n ≥ 1` and `λ = l / 2` with gap `500 n³ + A`, let `e_λ = l.dsKernel`. Then there is a
smooth compactly supported `α` on `U(diag ε)` with `∫ α(x⁻¹) e_λ(x⁻¹ g) dx = e_λ(g)` for all `g`. So
`β * e_λ = e_λ` for the function `β(x) = α(x⁻¹)`; the inverse comes from the convention of
`New.DiscreteSeries.smear`. -/
theorem HCParam.HasLargeGap.exists_bump_conv_dsKernel (hg : l.HasLargeGap A) :
    ∃ α : Bumps ε, ∀ g : USign ε,
      ∫ x : USign ε, α.val.val x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := by
  -- `smear l.dsCoeffSmooth.1 α` is `g ↦ ∫ y, α y⁻¹ • l.dsCoeff (g * y)`
  obtain ⟨α, hα⟩ : ∃ α : Bumps ε, (smear l.dsCoeffSmooth.val) α = l.dsGenerator.val :=
    exists_smear_dsCoeffSmooth_eq hg l.dsGenerator
  refine ⟨α, fun g ↦ ?_⟩
  -- evaluate at `g⁻¹`; `dsCoeff` at an inverse is the conjugate (`dsCoeff_inv`)
  have h_eval : ∫ y : USign ε, α.val.val y⁻¹ * l.dsCoeff ↑(g⁻¹ * y) = l.dsCoeff ↑g⁻¹ := by
    simpa using congrFun hα g⁻¹
  simpa [↓← dsCoeff_inv, mul_left_comm, dsKernel, integral_const_mul, ne_of_gt] using h_eval

/-! ### Rigidity of highest vectors -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-- Port shim: newer Mathlib's `Finset.one_le_prod₀` (absent from the old Mathlib). -/
theorem one_le_prod₀ {ι : Type*} {f : ι → ℝ} {s : Finset ι} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod (fun _ _ ↦ zero_le_one) hf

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

/-- A cusp kernel of order B on G_∞: a minimal idempotent e (`New.IsIdempotentKernel`) such that,
with ‖x‖ = ∏_w ‖x_w‖ for the operator norms, (a) ‖x‖^(B+1) e(x) is integrable, (b) α ∗ e = e for
some continuous compactly supported α, and (c) ‖x‖^B e(x) is bounded. -/
structure IsCuspKernel (B : ℕ) (e : GInf E s → ℂ) extends IsIdempotentKernel e where
  /-- Moment: |e(x)| ‖x‖ ^ (B + 1) is integrable, where ‖x‖ is the product over the infinite places
  of the operator norms. -/
  integrable_moment :
      Integrable fun x : GInf E s ↦
        ‖e x‖ * (∏ w : NumberField.InfinitePlace E, ‖(x w).val.val‖) ^ (B + 1)
  /-- Some continuous compactly supported `α` reproduces `e` by convolution: α ∗ e = e. -/
  exists_bump : ∃ α : GInf E s →C_c ℂ, ∀ y : GInf E s, ∫ x : GInf E s, α x * e (x⁻¹ * y) = e y
  /-- Decay of order `B`: |e(x)| ‖x‖ ^ B is bounded. -/
  decay : ∃ C : ℝ, ∀ x : GInf E s,
    ‖e x‖ * (∏ w : NumberField.InfinitePlace E, ‖(x w).val.val‖) ^ B ≤ C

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

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel

This file uses the Fock pairing `⟨P, Q⟩ = P(∂) Q (0)` (`New.fockPairing`) and Schur's lemma to show
that the Gram matrix `G = New.weylGram` times the matrix of the Fock pairings of the basis
`b_i = New.nablaBasis` (products of minors) of the semi-invariants `New.nablaFamily` is the hook
number `New.hookNumber κ N = ⟨f, f⟩`, the Fock pairing of `f = New.highestPoly` with itself.
It treats weights with one row at each place. It defines the squared
norm `New.weylNormSq ξ = re (ξ* G ξ)` and builds a tight frame of integral vectors. It shows that
this norm is submultiplicative under Cartan multiplication of polynomials of weights `κ` and `κ'`,
and defines the products of determinants `New.pairedDetProd`.

## Main definitions and results

* `New.weylGram_mul_fockPairing`, `New.fockPairing_toPoly_nablaBasis`: by Schur's lemma, `G` times
  the matrix of the Fock pairings `⟨b_i, b_j⟩` is the hook number `New.hookNumber`.
* `New.GL.comulMatrix`: the matrix `C`, in the bases `New.nablaBasis`, of multiplication of
  polynomials of weights `κ` and `κ'` into those of weight `κ + κ'`;
  `New.GL.vecMul_comulMatrix_eq_iff`: acting on row vectors, `C` multiplies polynomials;
  `New.GL.comulMatrix_mulVec_weylEval`: acting on columns, it sends an evaluation vector to a tensor
  product of two.
* `New.GL.comulMatrix_isometry`, `New.GL.comulMatrix_equivariant`, `New.GL.hasLeftInv_comulMatrix`:
  `C` is an isometry for the Gram matrices, intertwines the Schur matrices, and has a left inverse
  over `ℤ`.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.
* `New.mem_range_scalar_of_commute_schur` (`Lib.GLn.SchurModule.WeylKernel`): Schur's lemma, a
  matrix that commutes with `New.schur κ g` for all unitary `g` is scalar.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## The Fock form and the Gram matrix

A vector `ξ` pairs with a polynomial `P = ∑ c_k b_k` in two ways, by `ξ(P) = ∑ ξ_k c_k` and by the
Fock pairing `⟨ξ̂, P⟩` with `ξ̂ = New.toPoly n κ ξ`. By Schur's lemma the two are proportional, and
the factor is the hook number.
-/

/-!
## Weights with one row at each place

If only columns of height one occur, with `κ τ 1` of them at `τ`, the basis polynomials are
monomials in the first columns `z_τ` of variables.
-/

/-!
## The Hermitian norm

* `New.weylNormSq`: the squared norm `re (ξ* G ξ)` of a complex coordinate vector `ξ`.
* `New.GL.weylNormSq_weylEval_permArray`: the evaluation vector `New.weylEval` at the permutation
  array of enumerations of the rows has norm `1`.
* `New.GL.exists_tightFrame`: the hook number times the orthogonal projections of the basis tensors
  to the Weyl module form a tight frame of integral vectors; `New.GL.card_columnFilling_le` bounds
  the number of basis tensors.
-/

/-!
## Cartan multiplication and norms of products

`New.WeylIndexFamily n κ` indexes the basis, and `New.weylEval n κ y` is the vector of values of the
basis at `y`. The tensor product `(p, q) ↦ a p * b q` is written `(vecMulVec b a).vec`, since
`Matrix.vec` swaps the two indices.
-/

section Cartan

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.SetLike

namespace New.GL

variable {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

variable [IsDomain R] [Infinite R]

/-- Work over an infinite domain, and let `a ⊗ b` be the row vector `(vecMulVec b a).vec`, with
entry `b q * a p` at `(p, q)`. Then `a ⊗ b` times the multiplication matrix is `x` exactly when the
product of the polynomials with coordinates `a` (basis for `κ`) and `b` (basis for `κ'`) has
coordinates `x` (basis for `κ + κ'`). -/
lemma vecMul_comulMatrix_eq_iff {a : WeylIndexFamily n κ → R} {b : WeylIndexFamily n κ' → R}
    {x : WeylIndexFamily n (κ + κ') → R} :
    (vecMulVec b a).vec ᵥ* comulMatrix R n κ κ' = x ↔
      nablaCombination κ a * nablaCombination κ' b = nablaCombination (κ + κ') x := by
  -- Both sides say that the polynomials agree at every `y`: pair with `weylEval n (κ + κ') y` and
  -- use `comulMatrix_mulVec_weylEval`.
  have h_eval_product (y : ((τ : Φ) × n τ) × ℕ → R) :
      MvPolynomial.eval y
          (nablaCombination (κ + κ') ((vecMulVec b a).vec ᵥ* comulMatrix R n κ κ')) =
        MvPolynomial.eval y (nablaCombination κ a * nablaCombination κ' b) := by
    simp [comulMatrix_mulVec_weylEval, ← weylEval.eq_1, Fintype.linearCombination,
      ← dotProduct.eq_1,
      ← dotProduct_mulVec, mul_comm (a ⬝ᵥ _), vec_dotProduct_vec, mul_vecMulVec, vecMulVec_mulVec]
  rw [← nablaCombination_injective.eq_iff, MvPolynomial.funext_iff, MvPolynomial.funext_iff]
  simp only [h_eval_product]

/-- Over an infinite domain, the multiplication matrix `C` is an isometry for the Gram forms:
`Cᵀ (G κ ⊗ G κ') C = G (κ + κ')`, where `G` is the Gram matrix `weylGram` mapped into `R`. -/
lemma comulMatrix_isometry :
    (comulMatrix R n κ κ')ᵀ * ((weylGram n κ).map (Int.cast : ℤ → R) ⊗ₖ
        (weylGram n κ').map (Int.cast : ℤ → R) * comulMatrix R n κ κ') = weylGramOver := by
  -- Test on the evaluation vectors, which `C` sends to tensor products
  -- (`comulMatrix_mulVec_weylEval`).
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  -- The kernel for `κ + κ'` is the product of the kernels for `κ` and `κ'`.
  simp [comulMatrix_mulVec_weylEval, vecMul_comulMatrix_eq_iff,
    nablaCombination_weylGramOver_mulVec,
    pow_add, kronecker_mulVec_vec, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    mulVec_transpose, weylKernel, highestPoly, tableauPoly, Finset.prod_mul_distrib]

/-- The integer matrix whose row (p, q) lists the coordinates of the product of the basis minor
products b_p for κ and b_q for κ', in the basis for κ + κ', has an integer left inverse. -/
lemma hasLeftInv_comulMatrix : HasLeftInv (comulMatrix ℤ n κ κ') := by
  -- A basis tableau for `κ + κ'` splits into its first `κ` and last `κ'` columns of each height.
  -- `f k` and `g k` are the minor products of these columns; `f k * g k` is the basis element.
  let f (k : WeylIndexFamily n (κ + κ')) : MatrixPoly ((τ : Φ) × n τ) ℤ :=
    ∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ)
      (fun h j ↦ (k τ).val h (Fin.castAdd _ j) : Tableau (n τ) (rankAt n τ) (κ τ))
  let g (k : WeylIndexFamily n (κ + κ')) : MatrixPoly ((τ : Φ) × n τ) ℤ :=
    ∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ)
      (fun h j ↦ (k τ).val h (Fin.natAdd _ j) : Tableau (n τ) (rankAt n τ) (κ' τ))
  have hf (k : WeylIndexFamily n (κ + κ')) : f k ∈ nablaFamily ℤ n κ := prod_tableauPoly_mem_nabla
  have hg (k : WeylIndexFamily n (κ + κ')) : g k ∈ nablaFamily ℤ n κ' := prod_tableauPoly_mem_nabla
  have hfg (k : WeylIndexFamily n (κ + κ')) : f k * g k = nablaBasis ℤ n (κ + κ') k := by
    simp [f, g, nablaBasis, Fin.prod_univ_add, tableauPoly, Finset.prod_mul_distrib]
  -- Row `k` of the left inverse is the tensor product of the coordinates of the two factors.
  refine ⟨fun k ↦ (vecMulVec (Function.invFun (nablaCombination κ') (g k))
      (Function.invFun (nablaCombination κ) (f k))).vec,
    ext_row fun k ↦ vecMul_comulMatrix_eq_iff.mpr ?_⟩
  simp [Fintype.linearCombination_apply, ↓sum_coords_nablaBasis, hf, hg, hfg, one_apply]

end New.GL

end Cartan

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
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

include hS

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

attribute [local simp] _root_.GRHReadable.New.Space.schrodingerOp_schrodingerAct_boxIndicator
attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- Let `S` be disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `S`, and write Ψ⊗ for the
operator `V.schrodingerOp S Ψ` on 𝒮(V). For a finite adelic vector `y`, let y' be `y` kept at S ∪ S̄
and set to 0 elsewhere. Then applying the Heisenberg operator `V.ϱ` of `finVec` y' (zero archimedean
part, finite part αy') to Ψ⊗f gives (`schrodingerAct S y Ψ`)⊗f, where `schrodingerAct S y Ψ` is
x ↦ `selfDualAddChar E` (½ y*(2x + y)_S) · Ψ(x + y). -/
lemma rho_schrodingerOp [IsSchwartzBruhat S Ψ] (y : n → 𝔸f E) (f : 𝒮 V) :
    V.ϱ (finVec (idem S.conjClosure • y)) (V.schrodingerOp S Ψ f) =
      V.schrodingerOp S (schrodingerAct S y Ψ) f := by
  -- Write `Ψ` as a combination of translates of the box: `ϱ` and `schrodingerAct` compose by the
  -- same rule.
  obtain ⟨c, rfl⟩ := mem_range_schrodingerCombination hS (Φ := Ψ) inferInstance
  simp [hS, ← heisenbergRep_right_rho, Finsupp.sum, Heisenberg.Rep.mul,
    schrodingerAct_schrodingerAct]

end New.Space

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

/-! ## The Weil action on names and names over disjoint sets of places -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Finset _root_.Finset

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (n := n) S Ψ]

include hS
/-- Let S be disjoint from its conjugate, Ψ be Schwartz–Bruhat above S, g ∈ `G E s` with finite
component g_f = `g.snd`, and f ∈ 𝒮(V), and write Φ⊗ = `V.schrodingerOp S Φ` for the operator ∑ c_y
ϱ(αy₊) P^S (`heisenbergCombination`) whose matching function `schrodingerCombination S c` is Φ. Let
u = `V.ω g` (B⊗ f), where B(x) = `boxIndicator n S` (g_f x) is the indicator of the x with g_f x
integral at every place of S. Then u is fixed by P^S = `V.projOn S` (the mean over y ∈ Ô^n of the
finite Heisenberg operators above S ∪ S̄), and `V.ω g` (Ψ⊗ f) = Ψ′⊗ u with Ψ′(x) = Ψ(g_f⁻¹ x). -/
lemma omega_schrodingerOp (g : G E s) (f : 𝒮 V) :
    let u : 𝒮 V := V.ω g (V.schrodingerOp S (fun x : n → 𝔸f E ↦ boxIndicator n S (g.snd *ᵥ x)) f)
    V.projOn S u = u ∧
    V.ω g (V.schrodingerOp S Ψ f) = V.schrodingerOp S (fun x : n → 𝔸f E ↦ Ψ (↑g.snd⁻¹ *ᵥ x)) u := by
  classical
  intro u
  -- The linear map `T Φ = ω g (Φ (g ·) ⊗ f)` sends the box function to `u`, and it turns the
  -- action `schrodingerAct` on functions into `ϱ`.
  let M : Matrix n n (𝔸f E) := (↑g.snd : GL n (𝔸f E))
  let T : ((n → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 V :=
    (V.ω g ∘L .apply ℂ _ f).toLinearMap ∘ₗ V.schrodingerOp S ∘ₗ .funLeft ℂ ℂ M.mulVec
  have T_schrodingerAct (y : n → 𝔸f E) :
      T (schrodingerAct S y (boxIndicator n S)) = V.ϱ (finVec (idem S.conjClosure • y)) u := by
    obtain ⟨y, rfl⟩ : ∃ z : n → 𝔸f E, M *ᵥ z = y := mulVec_surjective_of_invertible M y
    -- The translation by the image of `y` is `g.adeleMatrix` applied to the translation by `y`.
    have h_vec : finVec (idem S.conjClosure • (M *ᵥ y)) =
        g.adeleMatrix *ᵥ finVec (idem S.conjClosure • y) := by
      rw [mulVec_finVec, map_snd_adeleMatrix, mulVec_smul]
    rw [h_vec, ← omega_rho, rho_schrodingerOp hS]
    simp [T, M, schrodingerAct, LinearMap.pi, LinearMap.funLeft, Function.comp_def, mulVec_add]
  -- Integral translations, corrected by `semichar`, fix the box function, so their mean fixes `u`.
  have h_fix_all : ∀ y ∈ stdLattice E n, V.finHeisenbergOp (idem S.conjClosure • y) u = u := by
    intro y hy
    have h_fix :
        T (semichar (idem S.conjClosure • y) • schrodingerAct S y (boxIndicator n S)) = u :=
      congrArg T (schrodingerAct_boxIndicator hS (integralBox_compl_inter.ge hy).right)
    simpa [finHeisenbergOp, T_schrodingerAct] using h_fix
  have h_fixed : V.projOn S u = u := V.map_projOn_eq_const 1 h_fix_all
  refine ⟨h_fixed, ?_⟩
  -- `T` and `· ⊗ u` agree on translates of the box function, hence on `Ψ (g⁻¹ ·)`.
  obtain ⟨c, hc⟩ : ∃ c : (n → 𝔸f E) →₀ ℂ,
      schrodingerCombination S c = fun x ↦
        Ψ (((↑(g.snd⁻¹) : GL n (𝔸f E)) : Matrix n n (𝔸f E)) *ᵥ x) :=
    mem_range_schrodingerCombination hS (hΨ.comp_mulVec g.snd⁻¹)
  calc
    _ = T (fun x ↦ Ψ (↑g.snd⁻¹ *ᵥ x)) := by simp [T, M, LinearMap.funLeft, Function.comp_def]
    _ = _ := by
      rw [← hc]
      simp [T_schrodingerAct, h_fixed, schrodingerOp_schrodingerAct_boxIndicator hS, Finsupp.sum]

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-- The residue ring of a modulus is finite, as the ideal is nonzero. -/
instance instFintypeResidueRing : Fintype 𝔪.ResidueRing :=
  haveI := finiteQuotientOfFreeOfNeBot 𝔪.ideal 𝔪.ne_bot
  Fintype.ofFinite _

instance instDecidableEqResidueRing : DecidableEq 𝔪.ResidueRing := Classical.decEq _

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

lemma generator_mem : 𝔪.generator.val ∈ Ô E := 𝔪.isGenerator_generator.mem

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
-- module Solutions.GRHReadable.Lib.Weil.Construction.ThetaJets
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jet series of theta functions and translation by rational vectors

Let V be a hermitian space with a point over a CM field E, with data space 𝒮(V). Let `α` be
the finite idele of the Weil data, let `finVec x` be the adelic vector `(0, α x)`, let
`finiteImage γ` be `α⁻¹ γ` in `(𝔸f E)ⁿ` (finite adeles) for γ in Eⁿ, so that
`finVec (finiteImage γ)` is `(0, γ)`, and let `V.ϱ (finVec x)` be translation along a finite vector
`x`. The file turns theta functions into Taylor series and Schur jet matrices, and defines when the
jets of two data are conjugate. For a standard space V it shows that translation by the finite image
of a rational vector acts on theta functions as the opposite real translation.

## Main definitions and results

* `New.Space.jetSeries`: the series of the theta values of `f` along the monomials; for standard `V`
  and `f` in the finite part it is the Taylor series of the theta function of `f`, scaled by `a`.
* `New.schurJet`: the matrix of jets of a power series along the entries of the Schur matrix.
* `New.Space.IsJetConjugate`: the jets of `f'` are the `σ`-conjugates of the jets of `f`, up to a
  permutation of the infinite places.
* `New.entireTheta_translate_finiteImage`: for standard `V`, `New.Space.entireTheta` turns
  translation by `finiteImage γ` into the twisted translation by `-realImage γ`.
* `New.semichar_finiteImage`: the semicharacter at the finite image of a rational vector is the
  inverse of the canonical multiplier at minus its real image.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.θ`, `New.Space.integrated`: The theta functional on the space `New.𝒮 V` of data, and
  the datum v ⊗ f for v in the Fock space and f in `New.𝒮 V`.
* `New.WeilData`: supplies the purely imaginary `j` (ȷ) in E, the finite idele `α` and the integer
  `traceOne` (c₀) with c₀ + c̄₀ = 1.
* `New.Space.entireTheta` sends `f` to `y ↦ f(y) exp(|y|²/2)` on real points; `New.Space.ϱ` is
  Heisenberg translation; `New.Space.finitePart` is the span of the finite translates of the vacuum.

## Relation to the literature

Known result: the theta functions of the Fock model of the adelic Weil representation. Source: Weil,
Sur certains groupes d'opérateurs unitaires. Part of a known result: Adelic Weil representation of a
unitary group and the invariant theta functional. See `Lib.Weil.MixedModel.ZeroTerm`.

See also `Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.DualPair.KernelLaws`.
-/

noncomputable section

/-!
## Standard spaces, Taylor series of theta functions and Schur jets

A weight `κ` gives the number `κ τ h` of columns of height `h` at the place `τ`.
`New.WeylIndexFamily (fun τ ↦ n) κ` indexes the coordinates of weight `κ` in rank `n` at each place.
`New.schur κ z` is the matrix of `z` in these coordinates. `New.jet R P F` is `P(∂) F` at `0`.
-/

namespace New

open _root_.NumberField _root_.MvPolynomial _root_.GRHReadable.Nat _root_.Nat _root_.Finsupp _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Fock

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} (V : Space E n s)

/-- The number of boxes in the columns of height below `N`, where `κ τ h` is the number of columns
of height `h` at the place `τ`. -/
abbrev boxes {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ τ : Φ, ∑ h ∈ Finset.range N, h * κ τ h

/-- The matrix of jets of a power series `F` in the entries of matrices `z τ` of size `n' × n`: the
entry at `(i', i)` is `P(∂) F` at `0`, for `P` the polynomial at `(i', i)` in `schur κ z`. -/
def schurJet {Φ R : Type} [Fintype Φ] [DecidableEq Φ] [CommRing R] (κ : Φ → ℕ → ℕ) :
    MvPowerSeries (Φ × n' × n) R →ₗ[R]
      Matrix (WeylIndexFamily (fun _ : Φ ↦ n') κ) (WeylIndexFamily (fun _ : Φ ↦ n) κ) R :=
  -- `F` goes to the matrix of the `jet R P F`, with `P` an entry of `schur κ` at the variables
  (LinearMap.mapMatrixLinear R ∘ₗ (jet R).flip).flip
    (schur κ fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ X (τ, b, c))

end New

/-! ## Conjugate jets and the constant term -/

/-!
## Rational vectors, translation of theta functions and the finite semicharacter

The laws for the translation and for the semicharacter follow from the invariance of vectors and
cocycles under rational points.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

section AlgFormDefs

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The gauge of ξ at g: the largest p-adic absolute value of a coordinate of g⁻¹·ι(ξ), where
ι = `ιₚ` maps ℂ to the p-adic field and g⁻¹ acts in weight (κ, e), at τ through the p-adic
component given by the embedding `weightEmbedding ιₚ τ`, x ↦ ι(Φ_τ(x̄)). So g acts through its
conjugate, the inverse transpose of g, and the gauge is the multiplicative form of the least
valuation of a coordinate. -/
def weylGauge (g : Gf E n) (ξ : WeylIndexFamily (fun _ : InfinitePlace E ↦ n) κ → ℂ) : ℝ :=
  ‖weylRep κ e (fun τ ↦
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val) *ᵥ ιₚ ∘ ξ‖

end AlgFormDefs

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
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles

Let `E` be a CM field with `New.HasPrimitiveRoot5040 E`, and let `F` be its maximal real subfield.
The file starts with a result on sums of two squares in quadratic algebras over `F`. It then proves
Landherr's theorem: a hermitian space that has an orthonormal frame at the finite places is
determined up to rational isometry by its signs at the infinite places. Finally it proves the Hasse
principle for cocycles of a cyclic Galois group of prime order in the definite unitary group, which
is used for base change. There `E' / E` is a Galois extension of CM fields of prime degree, and
`σ ≠ 1` generates its group.

## Main definitions and results

* `New.exists_sq_add_sq_quadraticAlgebra`: for `E` with a CM type, a totally positive `p` in `F` is
  a sum of two squares in `F[X] / (X² - (q p - B²))` for every `B` in `F`. This holds when `p` has
  valuation `1` outside a set `S` of finite places of `E`, and `q` has valuation `1` at the places
  of `S` and at their complex conjugates.
* `New.Core.exists_form_eq_one`: a hermitian matrix representing `1` over the adeles does so over
  `E`.
* `New.Core.exists_rat_frame_of_adelic`: the same for a diagonal matrix of signs, by induction on
  the columns.
* `New.Space.landherr`, `New.Space.exists_x_eq_and_ratEmbed_conj_eq`: two spaces with the same signs
  differ by a rational change of basis and by moving the point.
* `New.U.hasse_principle_coboundary`: a cocycle that splits over the finite adeles splits
  rationally; the proof combines Hilbert 90 for `GL n` with Landherr's theorem `New.Space.landherr`.

Notions from other files:
* `New.CMType`: makes the field `E` a CM number field with a chosen complex embedding `Φ w` of `E`
  for each infinite place `w`.
* `New.𝔸`: the product of one copy of `ℂ` for each infinite place of `E` and the finite adeles
  `𝔸f E`; this is the adele ring of `E` when `E` is totally complex.
* `New.Space`: a hermitian space with a point. It is a matrix `J` over `E` and `x : GL n (𝔸 E)`
  with `xᴴ J x` equal to `New.stdForm E s`, which is `diag(s)` at the infinite places and `1` at
  the finite places.

## Relation to the literature

Known result: Landherr's Hasse principle for hermitian forms. The Hasse principle is proved only
for adelically unimodular spaces of equal signature over a CM field containing the roots of unity of
order 5040. It uses Hasse's norm theorem and strong approximation for the adeles instead of
Hasse-Minkowski. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.
-/

/-!
## A totally positive number as a sum of two squares

Here `QuadraticAlgebra F μ 0` is `F[X] / (X² - μ)`.
-/

section SumOfTwoSquares

open _root_.Algebra _root_.QuadraticAlgebra _root_.GRHReadable.Set _root_.Set _root_.NumberField

/-- Let `E` be a CM field with a CM type and a primitive root of unity of order `5040`, and let `p`,
`q`, `B` lie in its maximal real subfield `F`. Suppose that `p` is totally positive and has
valuation `1` at every finite place of `E` outside `S`. Suppose also that `q` has valuation `1` at
every place of `S` and at its complex conjugate. Then `p` is a sum of two squares in
`F[X] / (X² - (q p - B²))`: it is the norm of an element of the extension of this algebra by a
square root of `-1`. -/
lemma New.exists_sq_add_sq_quadraticAlgebra {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    (p q B : maximalRealSubfield E) {S : Set (FinPlace E)} (hp_pos : IsTotallyPositive p)
    (hp_unit : ∀ w ∉ S, w.valuation E p = 1) (hq_unit : ∀ w ∈ S.conjClosure, w.valuation E q = 1) :
    ∃ z : QuadraticAlgebra (QuadraticAlgebra (maximalRealSubfield E) (q * p - B ^ 2) 0) (-1) 0,
      z.norm = ⟨p, 0⟩ := by
  classical
  -- In a number field `M` over `E⁺` with a square root of `μ = q p - B²`, the element `p` is
  -- everywhere locally a sum of two squares, hence globally by Hasse's norm theorem.
  set μ : maximalRealSubfield E := q * p - B ^ 2
  suffices key : ∀ {M : Type} [Field M] [NumberField M] (i : maximalRealSubfield E →+* M) (m : M),
      m * m = i μ → ∃ z : QuadraticAlgebra M (-1) 0, z.norm = i p by
    -- Apply this to `E⁺` if `μ` is a square there, and to the field `E⁺(√μ)` if not.
    obtain ⟨r, hr⟩ | h_square := Classical.em (∃ r : maximalRealSubfield E, r ^ 2 = μ + 0 * r)
    · obtain ⟨z, hz⟩ := key (.id _) r (by simpa [sq] using hr)
      exact ⟨⟨.C z.re, .C z.im⟩, by ext <;> simp_all [norm_def]⟩
    · have : Fact (∀ r : maximalRealSubfield E, r ^ 2 ≠ μ + 0 * r) := ⟨not_exists.1 h_square⟩
      have : NumberField (QuadraticAlgebra _ μ 0) := .of_module_finite (maximalRealSubfield E) _
      exact key (algebraMap _ (QuadraticAlgebra _ μ 0)) ω omega_mul_omega_eq_mk
  intro M _ _ i m hm
  refine exists_norm_eq_of_forall_mem_closure (fun σ ↦ hp_pos (σ.comp i)) fun w ↦ ?_
  -- Let `u` be a place of `E` above the place of `E⁺` below `w`.
  obtain ⟨u, hu⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) (w.comap i)
  -- The adele `a` that is `q⁻¹` on `S.conjClosure` and `p` elsewhere is a real unit, and its
  -- component at `u` is `s`.
  let a : 𝔸f E := algebraMap E (𝔸f E) (q⁻¹ - p) * idem S.conjClosure + algebraMap E (𝔸f E) p
  have ha_real : star a = a := by simp [a, mem_maximalRealSubfield_iff_star_eq.1]
  have ha_unit (v : FinPlace E) : Valued.v (a v) = 1 := by
    by_cases hv : v ∈ S.conjClosure
    · simp [a, hv, hq_unit v hv]
    · simp [a, hv, hp_unit v (hv ∘ .inl)]
  let s : maximalRealSubfield E := if u ∈ S.conjClosure then q⁻¹ else p
  have ha_u : a u = algebraMap E (u.adicCompletion E) (algebraMap (maximalRealSubfield E) E s) := by
    change a u = algebraMap E (𝔸f E) s u
    by_cases h : u ∈ S.conjClosure <;> simp [a, s, h]
  -- On `S.conjClosure`, `p = (B² + m²) q⁻¹` because `q p = B² + μ`; elsewhere `p = 1 * p`.
  obtain ⟨z, hz⟩ : ∃ z : QuadraticAlgebra M (-1) 0, z.norm * i s = i p := by
    by_cases h : u ∈ S.conjClosure
    · have hq_ne : i q ≠ 0 := (map_ne_zero i).2 fun hq ↦ by simpa [hq] using hq_unit u h
      exact ⟨⟨i B, m⟩, by simp [s, h, norm_def, hm, μ, field]⟩
    · exact ⟨1, by simp [s, h]⟩
  -- So `s` is a limit of norms from `E` at the place below `w`. Pass to the completion of `M` at
  -- `w` and multiply by `z.norm`: this continuous map sends `s` to `p`, and norms from `E`, which
  -- are sums of two squares, to sums of two squares.
  let f (t : LocField (w.comap i)) : LocField w :=
    algebraMap M (LocField w) z.norm * locMap i rfl t
  have hf_apply (t : maximalRealSubfield E) :
      f (algebraMap _ _ t) = algebraMap M (LocField w) (z.norm * i t) := by simp [f]
  rw [← hz, ← hf_apply]
  refine map_mem_closure ((continuous_locMap i rfl).const_mul _)
    (mem_closure_range_norm_of_apply_eq ha_real ha_unit hu ha_u) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨b, c, hbc⟩ := exists_norm_eq_sq_add_sq x
  have h_norm : (z * ⟨i b, i c⟩).norm = z.norm * i (norm (maximalRealSubfield E) x) := by
    rw [map_mul, hbc]
    simp [norm_def, sq]
  exact ⟨z * ⟨i b, i c⟩, by simp only [h_norm, hf_apply]⟩

end SumOfTwoSquares

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Cohomology _root_.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Function _root_.Function

-- `s` gives the signs of a space at the infinite places.
variable {E : Type} {n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Hasse principle for representing `1`: let `E` satisfy `New.HasPrimitiveRoot5040` and let `K` be
a hermitian matrix over `E`, possibly degenerate. If `zᴴ K z = 1` for an adelic vector `z`, then
`wᴴ K w = 1` for a vector `w` over `E`. -/
lemma Core.exists_form_eq_one [HasPrimitiveRoot5040 E]
    (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
  let N (u : Matrix n Unit E) : maximalRealSubfield E :=
    ⟨(uᴴ * (K * u)) () (), mem_maximalRealSubfield_iff_star_eq.2
      (star_dotProduct_mulVec_comm hK _ _)⟩
  -- First `u` with `N u` positive at infinity, then `v` with `N v` a unit at the finitely many
  -- places where `N u` is not, and at their conjugates.
  obtain ⟨u, hu_pos, -⟩ := exists_form_pos_and_unit z hz finite_empty
  have hu : (N u : E) ≠ 0 := fun h_zero ↦ by
    simpa [show (uᴴ * (K * u)) () () = 0 from h_zero] using hu_pos Classical.ofNonempty
  let S : Set (FinPlace E) := {w | w.valuation E (N u : E) ≠ 1}
  have hS : S.Finite := by simpa [S] using finite_setOf_valued_val_ne_one
                             (principalIdele (.mk0 _ hu))
  obtain ⟨v, -, hv_unit⟩ := exists_form_pos_and_unit z hz hS
  -- Each real embedding of `E⁺` is the restriction of some `Φ w`.
  have h_tot : IsTotallyPositive (N u) := fun φ ↦ by
    obtain ⟨w, hw⟩ := bijective_cmType_restrict.surjective (ofRealHom.comp φ)
    exact (hu_pos w).trans_eq (congrArg re (RingHom.congr_fun hw (N u)))
  -- With `2 B = uᴴ K v + vᴴ K u` and `μ = N v * N u - B²`, write `N u` as a sum of the two squares
  -- `(p + r √μ)²` and `(q + s √μ)²`.
  let B : maximalRealSubfield E := (N (u + v) - N u - N v) / (1 + 1)
  let μ : maximalRealSubfield E := N v * N u - B ^ 2
  obtain ⟨p, q, r, s, h_re, h_im⟩ : ∃ p q r s : maximalRealSubfield E,
      p * p + q * q + μ * (r * r + s * s) = N u ∧ p * r + q * s = 0 := by
    obtain ⟨⟨x, y⟩, hxy⟩ :=
      exists_sq_add_sq_quadraticAlgebra (N u) (N v) B h_tot (fun _ ↦ not_not.1) hv_unit
    obtain ⟨h_re, h_im⟩ : x.re * x.re + μ * x.im * x.im + (y.re * y.re + μ * y.im * y.im) = N u ∧
        x.re * x.im + x.im * x.re + (y.re * y.im + y.im * y.re) = 0 := by
      simpa [QuadraticAlgebra.norm_def, QuadraticAlgebra.ext_iff] using hxy
    exact ⟨x.re, y.re, x.im, y.im, by linear_combination h_re, by linear_combination h_im / 2⟩
  obtain ⟨i, hi_sq, hi_star⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  -- Let `α = p + i q` and `β = i (r + i s)`. The vector `(α / N u) u + β (v - (B / N u) u)` has
  -- norm `(ᾱ α + μ β̄ β) / N u = 1`. The cross terms cancel because `ᾱ β` is real (as
  -- `p r + q s = 0`) and `uᴴ K (v - (B / N u) u)` is skew.
  let form (x y : Matrix n Unit E) : E := (xᴴ * (K * y)) () ()
  have h_expand (a b : E) : form (a • u + b • v) (a • u + b • v) =
      star a * a * N u + star a * b * form u v + star b * a * form v u + star b * b * N v := by
    simp [form, N, Matrix.add_mul, Matrix.mul_add]
    ring
  have hB : form u v + form v u = 2 * B := by
    simp [form, B, N, Matrix.add_mul, Matrix.mul_add]
    ring
  have hI_sq : (i : E) * i = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hi_sq
  have hI_star : star (i : E) = -i := by simpa using congrArg (algebraMap (𝓞 E) E) hi_star
  have h_real (x : maximalRealSubfield E) : star (x : E) = x :=
    mem_maximalRealSubfield_iff_star_eq.1 x.2
  have h_re_coe : (p * p + q * q + (N v * N u - B ^ 2) * (r * r + s * s) : E) = N u :=
    congrArg Subtype.val h_re
  have h_im_coe : (p * r + q * s : E) = 0 := congrArg Subtype.val h_im
  obtain ⟨α, β, hα, hβ, h_cross⟩ : ∃ α β : E, star α * α = p * p + q * q ∧
      star β * β = r * r + s * s ∧ star β * α = star α * β := by
    refine ⟨p + q * i, r * i - s, ?_⟩
    simp only [star_add, star_sub, star_mul', h_real, hI_star]
    exact ⟨by linear_combination -(q * q : E) * hI_sq, by linear_combination -(r * r : E) * hI_sq,
      by linear_combination -(2 * i : E) * h_im_coe⟩
  let w : Matrix n Unit E := ((α - β * B) / N u) • u + β • v
  have h_norm : form w w = 1 := by
    simp only [w, h_expand, star_div₀, star_sub, star_mul', h_real]
    field_simp
    linear_combination h_re_coe + hα + (N v * N u - B ^ 2 : E) * hβ
      + (star α * β - star β * β * B) * hB + (form v u - B) * h_cross
  exact ⟨w, ext fun _ _ ↦ by simpa only [form, Matrix.mul_assoc, one_apply_eq] using h_norm⟩

variable [HasPrimitiveRoot5040 E]

/-- Hasse principle for partial frames: let `E` satisfy `New.HasPrimitiveRoot5040`, let `J` be
hermitian over `E`, possibly degenerate, let `s` be a family of signs indexed by `n`, and let `D` be
the diagonal matrix with the sign `s i` at `i ∈ t` and `0` elsewhere. If `Xᴴ J X = D` for a square
matrix `X` over the adeles `𝔸 E`, into which `toAdele` embeds `E`, then `Aᴴ J A = D` for a square
matrix `A` over `E`. -/
lemma Core.exists_rat_frame_of_adelic (t : Finset n) {J : Matrix n n E} {X : Matrix n n (𝔸 E)}
    (hJ : Jᴴ = J) (hX : Xᴴ * J.map toAdele * X = ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = ∑ i ∈ t, Matrix.single i i (s i : E) := by
  -- Induction on `t`: split off a rational vector `w` of norm `s j` and pass to its complement.
  induction t using Finset.induction generalizing J X with
  | empty => exact ⟨0, by simp⟩
  | insert j t hj ih =>
    -- `X * u`, column `j` of `X` times the sign `c`, has norm `1` for `c • J`; so has some
    -- rational `w`.
    let c : E := s j
    let u : Matrix n Unit (𝔸 E) := Matrix.single j () (toAdele c)
    set D : Matrix n n (𝔸 E) := ∑ i ∈ insert j t, Matrix.single i i (s i : 𝔸 E)
    have h_column : D * u = toAdele c • u := by
      simp +contextual [D, Matrix.sum_mul, Finset.sum_eq_single j, u, c]
    have hu : uᴴ * u = 1 := by simp [u, c, ← ext_iff, ← Int.cast_mul]
    have h_Xu_norm : (X * u)ᴴ * (c • J).map toAdele * (X * u) = 1 :=
      calc _ = toAdele c • (uᴴ * (Xᴴ * J.map toAdele * X * u)) := by
            simp [map_smul', Matrix.mul_assoc]
        _ = 1 := by simp [hX, h_column, hu, smul_smul, c, ← Int.cast_mul]
    obtain ⟨w, hw⟩ : ∃ w : Matrix n Unit E, wᴴ * (c • J) * w = 1 :=
      exists_form_eq_one (c • J) (by simp [c, hJ]) (X * u) h_Xu_norm
    -- Shear `X` to `X'`: column `j` becomes `0`, and `a * r i` times `X * u` is added to column
    -- `i ≠ j`. Here `r i` is the product of `w` with that column, and `a` has the same norm as
    -- `b = 1 + wᴴ J X u a`.
    let v : Matrix Unit n (𝔸 E) := (wᴴ * J).map toAdele
    let r : Matrix Unit n (𝔸 E) := v * X * (1 + -u * uᴴ)
    obtain ⟨a, b, hb, h_norm⟩ := exists_norm_eq_norm_one_add_mul (v * X * u)
    let ρ : Matrix Unit n (𝔸 E) := a * r + -uᴴ
    let X' : Matrix n n (𝔸 E) := X + X * u * ρ
    have h_pair : v * X' = b * r := by
      simp [← hb, X', ρ, r, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul]
      abel
    have h_row : uᴴ * D = toAdele c • uᴴ := by
      simpa [D, conjTranspose_sum, c] using congrArg Matrix.conjTranspose h_column
    have hD : D = (∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) + toAdele c • (u * uᴴ) := by
      simp [D, u, c, hj, add_comm, ← Int.cast_mul]
    have h_shear : X'ᴴ * J.map toAdele * X' =
        (∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) + toAdele c • (rᴴ * (aᴴ * a) * r) :=
      calc _ = (1 + u * ρ)ᴴ * D * (1 + u * ρ) := by
            simp [← hX, X', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = D + toAdele c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) :=
            conjTranspose_one_add_mul_mul_self hu h_column h_row ρ
        _ = _ := by
            simp [hD, ρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
    -- Let `J'` be `J` projected to the orthogonal complement of `w`. The shear adds `c rᴴ aᴴ a r`
    -- to the Gram matrix for `t`, and the projection subtracts `c rᴴ bᴴ b r`, which is the same.
    let J' : Matrix n n E := J - c • J * w * wᴴ * J
    have h_frame : X'ᴴ * J'.map toAdele * X' = ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E) :=
      calc _ = X'ᴴ * J.map toAdele * X' - toAdele c • ((v * X')ᴴ * (v * X')) := by
            simp [J', v, hJ, Matrix.map_sub, map_smul', Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]
        _ = _ := by simp [h_shear, h_pair, h_norm, Matrix.mul_assoc]
    obtain ⟨A, hA⟩ := ih (by simp [J', c, hJ, Matrix.mul_assoc]) h_frame
    -- Project the columns of `A` to the orthogonal complement of `w` and add `w` to column `j`.
    rw [Finset.sum_insert hj, add_comm, ← hA]
    exact exists_gram_eq_gram_compl_add_single hJ (by simp [c]) (by simp [c, ← Int.cast_mul]) hw A j

end New

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

/-- A coefficient ring is an ℓ-adic integer ring; its quotients by nonzero ideals are finite, as
these ideals are open and the ring is compact. -/
noncomputable instance instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars : PadicIntegerRing O ℓ where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

end CoeffRing

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.PrimeNotation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Notation at a prime, and elements of prime-power norm at split primes

For primes `p` and `d ≡ 7 mod 8`, the file defines the numbers and sets of exponents attached to `p`
and the imaginary quadratic field `K = ℚ(√-d)`, and computes them when `p` is split, inert or
ramified. For a prime `p` that splits in `K`, it then finds an element whose norm is a power of `p`
and whose conjugate is a unit at the `p`-adic place.

The statements use the following notions, for primes `p` and `d`; from `piPrime_mem_quadInt` on,
`d ≡ 7 mod 8` is assumed, and `quadInt d` is the ring of integers of `K` inside `ℂ`.

* `chiK d p`: the Legendre symbol `(p / d)`; for `d ≡ 7 mod 8` it is `1`, `-1`, `0` when `p` is
  split, inert, ramified in `K`.
* `primeNorm d p`, also written `q_p`: `p ^ 2` if `(p / d) = -1`, and `p` otherwise.
* `ιₚ : ℂ →+* ℂ_[p]`: the embedding given by an instance `PadicPlace p`; the valuation `v` of
  `ℂ_[p]` with `v(p) = 1` is expressed by `‖x‖ = p ^ (-v(x))`.

## Main definitions and results

* `New.piPrime`, `New.piPrimeValuation`: the number `π_p`, which is `√-d` for `p = d` and `p`
  otherwise, and its valuation `v(π_p)`, which is `1 / 2` for `p = d` and `1` otherwise.
* `New.varpiValuation`, `New.gammaPrime`: the numbers `ρ_p = v(π_p) / (q_p - 1)` and
  `γ_p = 1 / (p - 1) - ρ_p`.
* `New.partnerExponents`, `New.positivePartnerExponents`: the sets `I_p°` and `I_p`. The set `I_p°`
  consists of the odd numbers if `p` is inert, of all numbers if `p = d`, and is empty if `p`
  splits; `I_p` consists of its positive elements.
* `New.hasSum_gammaPrime`: `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.
* `New.piPrime_mul_conj`, `New.norm_piPrime`, `New.norm_piPrime_eq_rpow_pow`: the norm of `π_p` at a
  non-split prime, its valuation, and the relation `v(π_p) = (q_p - 1) ρ_p`.
* `New.exists_mul_conj_eq_pow`: for a prime `p` that splits in `K` there is an `α` in the ring of
  integers with `α ᾱ` a positive power of `p` and `ᾱ` a `p`-adic unit; the proof takes a generator
  of a power of the prime of `K` induced by the `p`-adic place.

## Relation to the literature

Known result: decomposition of primes in `ℚ(√-d)` and elements of prime-power norm at split primes.
The existence of `α` follows from the finiteness of the class group. The numbers `ρ_p`, `γ_p` and
the sets of exponents are notation, and the sum for `γ_p` is a geometric series.
-/

section PrimeNotation

open _root_.ComplexConjugate

namespace New
/-- The number `π_p`, as a complex number: `√-d = I * √d` if `p = d`, and `p` otherwise. -/
noncomputable def piPrime (d p : ℕ) : ℂ := if p = d then .I * √d else p

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

/-- The valuation `v(π_p)` of the number `π_p = piPrime d p`, with `v(p) = 1`: it is `1 / 2` if
`p = d`, and `1` otherwise (see `New.norm_piPrime`). -/
noncomputable def piPrimeValuation (d p : ℕ) : ℝ := if p = d then 1 / 2 else 1

lemma piPrimeValuation_self (d : ℕ) : piPrimeValuation d d = 1 / 2 := ite_eq_left rfl

lemma piPrimeValuation_of_ne {d p : ℕ} (hd : p ≠ d) : piPrimeValuation d p = 1 := ite_eq_right hd

lemma piPrimeValuation_pos (d p : ℕ) : 0 < piPrimeValuation d p := by
  unfold piPrimeValuation
  positivity

lemma half_le_piPrimeValuation (d p : ℕ) : 1 / 2 ≤ piPrimeValuation d p := by
  grind [piPrimeValuation]

/-- The number `ρ_p = v(π_p) / (q_p - 1)`, where `v(π_p) = piPrimeValuation d p` and
`q_p = primeNorm d p`. For primes `p` and `d ≡ 7 mod 8` it is `1 / (p - 1)`, `1 / (p² - 1)`,
`1 / (2 p - 2)` when `p` is split, inert, ramified in `ℚ(√-d)`. -/
noncomputable def varpiValuation (d p : ℕ) [Fact d.Prime] : ℝ :=
  piPrimeValuation d p / (primeNorm d p - 1)

/-! ### The sets `I_p°` and `I_p` of exponents -/

/-- The set `I_p°` of exponents at a prime `p`: the odd numbers if the Legendre symbol `chiK d p` is
`-1`, all numbers if `p = d`, and none otherwise; for `d ≡ 7 mod 8` these cases are `p` inert,
ramified, split in `ℚ(√-d)`. The partners of an infinite place `τ` are the places `-p ^ e τ`
(`New.Parameters.partner`) with `e` in this set. -/
def partnerExponents (d p : ℕ) [Fact d.Prime] : Set ℕ := {e : ℕ | p = d ∨ chiK d p = -1 ∧ Odd e}

/-! ### The norm and the valuation of `π_p` -/

lemma piPrime_mem_quadInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] : piPrime d p ∈ quadInt d := by
  unfold piPrime
  split_ifs
  exacts [I_mul_sqrt_mem_quadInt d, natCast_mem _ p]

lemma piPrime_ne_zero (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] :
    piPrime d p ≠ 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  unfold piPrime
  split_ifs <;> simp_all

/-- For primes `p` and `d ≡ 7 mod 8` such that `p` does not split in `K = ℚ(√-d)`, that is,
with Legendre symbol `chiK d p = (p / d) ≠ 1`, the number `π_p = piPrime d p` (which is `√-d` if
`p = d` and `p` otherwise) has the norm `q_p = primeNorm d p`, which is `p ^ 2` if `p` is inert
and `p` if it ramifies. -/
lemma piPrime_mul_conj (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : piPrime d p * conj (piPrime d p) = primeNorm d p := by
  obtain ⟨rfl, h_zero⟩ | ⟨hd, h_one | h_neg_one⟩ := chiK_cases d p
  · simp [piPrime, primeNorm, ↓h_zero, Complex.ext_iff, Real.mul_self_sqrt p.cast_nonneg]
  · exact absurd h_one hp
  · simp [piPrime, primeNorm, hd, h_neg_one, sq]

/-- Under the embedding `ιₚ : ℂ →+* ℂ_[p]` given by a `PadicPlace p`, the number `π_p` (`√-d` if
`p = d`, else `p`) has valuation `piPrimeValuation d p`, which is `1 / 2` for `p = d` and `1`
otherwise. -/
lemma norm_piPrime (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ = p ^ (-piPrimeValuation d p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_norm_sq : ‖ιₚ (piPrime p p)‖ ^ 2 = ((p : ℝ) ^ (-piPrimeValuation p p)) ^ 2 :=
      calc
        _ = ‖-(p : ℂ_[p])‖ := by rw [piPrime, ite_eq_left rfl, ← norm_pow, map_I_mul_sqrt_sq]
        _ = (p : ℝ) ^ (-1 : ℝ) := by rw [norm_neg, norm_p_eq_inv, Real.rpow_neg_one]
        _ = _ := by norm_num [← Real.rpow_mul_natCast p.cast_nonneg, piPrimeValuation_self]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h_norm_sq
  · rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv, piPrimeValuation_of_ne hd,
      Real.rpow_neg_one]

lemma norm_piPrime_lt_one (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ < 1 := by
  rw [norm_piPrime]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (Fact.out : p.Prime).one_lt)
    (neg_lt_zero.2 (piPrimeValuation_pos d p))

/-- The image `ιₚ π_p` of the number `π_p` in the ring of integers of `ℂ_p`, for the `p`-adic
place that is given by the instance `PadicPlace p`. -/
noncomputable def piPrimeInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] : valRingCp p := ⟨ιₚ (piPrime d p), (norm_piPrime_lt_one d).le⟩

lemma coe_piPrimeInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    (piPrimeInt d : ℂ_[p]) = ιₚ (piPrime d p) := rfl

/-- In `valRingCp p`, the ring of integers of `ℂ_p`, the image `piPrimeInt d` of the number `π_p`
(`√-d` if `p = d`, and `p` otherwise; the prime `p` is implicit in the notation) divides `p`. -/
lemma piPrimeInt_dvd_natCast (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] : piPrimeInt d ∣ (p : valRingCp p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_sq : ιₚ (piPrime p p) ^ 2 = -p := by rw [piPrime, ite_eq_left rfl, map_I_mul_sqrt_sq]
    exact ⟨-piPrimeInt p, Subtype.ext (by simp [coe_piPrimeInt, ← sq, h_sq])⟩
  · exact ⟨1, Subtype.ext (by simp [coe_piPrimeInt, piPrime, hd])⟩

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.InseparableDegree
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The inseparable degree

For `α ∈ 𝒪_K` let `o(α)` be the order in `y` of `y(α z) ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`.

* `New.CMLattice.insepDegree_le`: `o(α) ≤ α ᾱ` for `α ≠ 0`, since `x(α z)` is, up to a unit, an
  integral polynomial in `x` with a unit coefficient in a degree at most `α ᾱ`.
* `New.CMLattice.insepDegree_piPrime_le`: `o(π_p) ≤ q_p` for every prime `p`.

## Notation

* `C : CMLattice d` is a lattice `Λ` stable under `𝒪_K = quadInt d`, the ring of integers of
  `K = ℚ(√-d)` in `ℂ`, with a point `t = C.t` of order two modulo `Λ`.
* `ιₚ : ℂ →+* ℂ_[p]` is the chosen place, `𝒪 = valRingCp p` is the valuation ring of `ℂ_[p]`, and
  `seriesToCp` is the inclusion `𝒪[[X]] → ℂ_[p][[X]]`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its coefficients.
* `x` and `y` are the series of `C.translatedX` and `C.translatedY`, the coordinates of the curve
  `y ^ 2 + a₁ x y = x ^ 3 + x` at `z + t`, and `C.integralSeriesRing` is the ring `𝒪[[y]]`; `σ` is
  the sigma function of `Λ` and `θ = C.θ` its normalised twisted translate by `t`, with `θ(0) = 1`
  and `σ ^ 2 = x θ ^ 2`.

## Relation to the literature

Known result: the inseparable degree of the reduction of an isogeny is at most its degree. This
gives the bound on the height of the formal group in Deuring's criterion. Sources: Deuring, Die
Typen der Multiplikatorenringe elliptischer Funktionenkörper; Blake, A Deuring criterion for abelian
varieties, arXiv 1311.5454, Theorem 1.1; Bluher, Formal groups, elliptic curves, and some theorems
of Couveignes, ANTS-III, LNCS 1423 (1998), 3.2 and 6.1 (numbering of arXiv math/9708215).
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsLocalRing _root_.ComplexConjugate

namespace New

/-- Over a field, the order of `f(g)` is the product of the orders of `f` and `g`, for a power
series `g` without constant term. -/
lemma order_subst {k : Type*} [Field k] {g : k⟦X⟧} (hg : constantCoeff g = 0) (f : k⟦X⟧) :
    order (subst g f : k⟦X⟧) = f.order * g.order := by
  have hg_subst : HasSubst g := .of_constantCoeff_zero' hg
  obtain rfl | hf := eq_or_ne f 0
  · rw [← coe_substAlgHom hg_subst, map_zero, order_zero,
      ENat.top_mul (order_ne_zero_iff_constCoeff_eq_zero.2 hg)]
  -- Write `f = X ^ n * u` with `u(0) ≠ 0`; then `f(g) = g ^ n * u(g)`, and `u(g)` is a unit.
  have hu : IsUnit (divXPowOrder f) :=
    isUnit_iff_constantCoeff.2 (Ne.isUnit (mt constantCoeff_divXPowOrder_eq_zero_iff.1 hf))
  have hu_subst : order (subst g (divXPowOrder f) : k⟦X⟧) = 0 := by
    simpa only [← coe_substAlgHom hg_subst] using order_zero_of_isUnit (hu.map _)
  have h_eq : (subst g f : k⟦X⟧) = g ^ f.order.toNat * subst g (divXPowOrder f) := by
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
    rw [subst_mul hg_subst, subst_pow hg_subst, subst_X hg_subst]
  rw [h_eq, order_mul, order_pow, hu_subst, add_zero, nsmul_eq_mul, coe_toNat_order hf]

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The order in `y` of a series `f ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`: write `f = g(y)` with
`g ∈ 𝒪[[X]]` and take the order of the reduction of `g`. Here `y` is the Taylor series of
`C.translatedY`. The value for `f` outside `𝒪[[y]]` has no meaning. -/
noncomputable def reducedOrder (f : ℂ_[p]⟦X⟧) : ℕ∞ :=
  let expansion : (valRingCp p)⟦X⟧ :=
    Function.invFun (fun g ↦ subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) f
  (expansion.map (residue (valRingCp p))).order

lemma constantCoeff_taylorVia_translatedY : constantCoeff (taylorVia ιₚ C.translatedY) = 0 :=
  C.isSeriesGenerator_translatedY.constantCoeff_eq_zero

/-- Every element of `C.integralSeriesRing = 𝒪[[y]]` is `g(y)` for an integral series `g`. -/
lemma exists_eq_subst_of_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) :=
  (C.isSeriesGenerator_translatedY.mem_iff f).1 hf

/-- For an integral series `g ∈ 𝒪[[X]]`, viewed in `ℂ_[p][[X]]` by `seriesToCp`, the reduced order
of `g(y)` is the order of the reduction of `g` modulo the maximal ideal of `𝒪`, where `y` is the
Taylor series of `C.translatedY`. -/
lemma reducedOrder_subst_translatedY (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order := by
  have h_inj : Function.Injective fun u : (valRingCp p)⟦X⟧ ↦
      (subst (taylorVia ιₚ C.translatedY) (seriesToCp u) : ℂ_[p]⟦X⟧) :=
    C.isSeriesGenerator_translatedY.subst_injective.comp seriesToCp_injective
  rw [reducedOrder, Function.leftInverse_invFun h_inj g]

/-- The reduced order (the order in `y` modulo the maximal ideal) is additive on products in
`C.integralSeriesRing = 𝒪[[y]]`. -/
lemma reducedOrder_mul {f g : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hg : g ∈ C.integralSeriesRing) :
    C.reducedOrder (f * g) = C.reducedOrder f + C.reducedOrder g := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  obtain ⟨v, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hg
  rw [← subst_mul (.of_constantCoeff_zero' C.constantCoeff_taylorVia_translatedY), ← map_mul,
    reducedOrder_subst_translatedY, map_mul, order_mul, reducedOrder_subst_translatedY,
    reducedOrder_subst_translatedY]

/-- Let `T ∈ C.integralSeriesRing = 𝒪[[y]]` have no constant term and let `g` be an integral series.
The reduced order of `g(T)` (its order in `y` modulo the maximal ideal) is the order of the
reduction of `g` times the reduced order of `T`. -/
lemma reducedOrder_subst {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst T (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order * C.reducedOrder T := by
  -- With `T = u(y)` we have `g(T) = g(u)(y)`, and reduction commutes with substitution.
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hT
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hy₀ : constantCoeff y = 0 := C.constantCoeff_taylorVia_translatedY
  have hu₀ : constantCoeff u = 0 := Subtype.ext (by rwa [constantCoeff_subst_eq hy₀] at hT₀)
  have hu : HasSubst u := .of_constantCoeff_zero' hu₀
  have h_comp : (subst (subst y (seriesToCp u) : ℂ_[p]⟦X⟧) (seriesToCp g) : ℂ_[p]⟦X⟧) =
      subst y (seriesToCp (subst u g)) := by
    rw [show seriesToCp (subst u g) = subst (seriesToCp u) (seriesToCp g) from map_subst hu g,
      subst_comp_subst_apply (.of_constantCoeff_zero (by rwa [constantCoeff_subst_eq hy₀] at hT₀))
        (.of_constantCoeff_zero' hy₀)]
  rw [h_comp, reducedOrder_subst_translatedY, reducedOrder_subst_translatedY,
    show map (residue (valRingCp p)) (subst u g) = subst (u.map _) (g.map _) from map_subst hu g,
    order_subst (by simp [← coeff_zero_eq_constantCoeff_apply, hu₀])]

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` whose constant coefficient has norm one has the
reduced order (the order in `y` modulo the maximal ideal) zero. -/
lemma reducedOrder_eq_zero {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hf₀ : ‖constantCoeff f‖ = 1) : C.reducedOrder f = 0 := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  rw [constantCoeff_subst_eq C.constantCoeff_taylorVia_translatedY] at hf₀
  have hu : IsUnit u := isUnit_iff_constantCoeff.2 (isUnit_integer_iff_norm_eq_one.2 hf₀)
  rw [reducedOrder_subst_translatedY, order_zero_of_isUnit (hu.map _)]

variable [PrimeSevenModEight d]

/-- The number `o(α)`: the order in `y` of `y(α z)` modulo the maximal ideal of `𝒪`, where `y` is
the Taylor series of `C.translatedY`. -/
noncomputable def insepDegree (α : ℂ) : ℕ∞ :=
  C.reducedOrder (rescale (ιₚ α) (taylorVia ιₚ C.translatedY))

/-- For `α` in the ring of integers `quadInt d` of `ℚ(√-d)`, the series `y(α z)` lies in
`C.integralSeriesRing = 𝒪[[y]]`, where `y` is the Taylor series of `C.translatedY`. -/
lemma rescale_translatedY_mem_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) :
    rescale (ιₚ α) (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  obtain ⟨ν, hν⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt hα)
  exact C.rescale_translatedY_mem_integralSeriesRing hν

/-- For `α` in the ring of integers `quadInt d` and `f ∈ C.integralSeriesRing = 𝒪[[y]]`, the reduced
order of `f(α z)` is the reduced order of `f` times `o(α) = C.insepDegree α`. -/
lemma reducedOrder_rescale {α : ℂ} (hα : α ∈ quadInt d) {f : ℂ_[p]⟦X⟧}
    (hf : f ∈ C.integralSeriesRing) :
    C.reducedOrder (rescale (ιₚ α) f) = C.reducedOrder f * C.insepDegree α := by
  obtain ⟨g, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  have hy₀ := C.constantCoeff_taylorVia_translatedY (p := p)
  rw [rescale_subst hy₀, reducedOrder_subst_translatedY, insepDegree,
    C.reducedOrder_subst (C.rescale_translatedY_mem_of_mem_quadInt hα)
      (constantCoeff_rescale.trans hy₀)]

/-- The inseparable degree is multiplicative on the ring of integers `quadInt d`. -/
lemma insepDegree_mul {α β : ℂ} (hα : α ∈ quadInt d) (hβ : β ∈ quadInt d) :
    C.insepDegree (α * β) = C.insepDegree α * C.insepDegree β := by
  rw [insepDegree, map_mul, ← rescale_rescale,
    C.reducedOrder_rescale hβ (C.rescale_translatedY_mem_of_mem_quadInt hα), ← insepDegree]

/-- The torsion value (the value at `0` of the twisted translate) of the square of the sigma
function `σ`, in degree two (the degree of `σ ^ 2` as a section: `σ ^ 2 ∈ C.sections 2`), at the
point `t` of order two is a unit at the place `ιₚ`. Indeed the torsion value at `t` of `θ`, the
normalised twisted translate of `σ` by `t`, vanishes. -/
lemma norm_torsionValue_sigma_sq_t : ‖ιₚ (C.torsionValue 2 (C.σ ^ 2) C.t)‖ = 1 := by
  have hθ : C.torsionValue 1 C.θ C.t = 0 := by
    simp [torsionValue_eq, C.theta_eq_zero_iff.2 C.two_t_mem]
  have hσ : ‖ιₚ (C.torsionValue 1 C.σ C.t)‖ = 1 := by
    simpa [hθ] using C.max_norm_torsionValue (p := p)
      (⟨2, two_ne_zero, by simpa [two_mul] using C.two_t_mem⟩ : C.IsTorsion C.t)
  rw [C.torsionValue_pow 2 1, map_pow, norm_pow, hσ, one_pow]

/-- If `α ≠ 0` lies in the ring of integers `quadInt d` and has the norm `ν`, then `t / α` is a
torsion point: `2 ν · (t / α) = ᾱ · 2 t` lies in the lattice. -/
lemma isTorsion_t_div {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.IsTorsion (C.t / α) := by
  have h_eq : ((2 * ν : ℕ) : ℂ) * (C.t / α) = conj α * (C.t + C.t) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← hν]
    field
  exact ⟨2 * ν, mul_ne_zero two_ne_zero fun hν_zero ↦ by simp [hν_zero, hα₀] at hν,
    by simpa only [h_eq] using C.mul_mem_of_quadInt (conj_mem_quadInt hα) C.two_t_mem⟩

/-- Let `α ≠ 0` lie in the ring of integers `quadInt d` and have the norm `ν`. As Taylor series over
`ℂ_[p]`, `σ(α z) ^ 2 = θ ^ (2 ν) R(x)` with `x` the series of `C.translatedX`, for a polynomial `R`
whose coefficients are integral at the place `ιₚ` and which has a unit coefficient in a degree at
most `ν`. Here `σ` is the sigma function of the lattice and `θ` is its normalised twisted translate
by the point `t` of order two. -/
lemma exists_rescale_sigma_sq_eq {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ R : Polynomial ℂ,
      (∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1) ∧
      (∃ i ≤ ν, ‖ιₚ (R.coeff i)‖ = 1) ∧
      rescale (ιₚ α) (taylorVia ιₚ (C.σ ^ 2)) =
        taylorVia ιₚ C.θ ^ (2 * ν) * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by
  -- `σ(α z) ^ 2` is an even section of degree `2 ν` with integral torsion values; the monomial
  -- section of `(a, b, 0)` is `θ ^ a (σ ^ 2) ^ b`.
  have h_isog : C.IsIsogeny C.periodPair α ν := ⟨C.mul_mem_of_quadInt hα, by rw [hν]⟩
  have h_sec : C.σ ^ 2 ∈ C.sections 2 := by
    simpa [monomialSection] using C.monomialSection_mem (0, 1, 0)
  have h_int : C.HasIntegralValues 2 (C.σ ^ 2) := by
    simpa [monomialSection] using C.hasIntegralValues_monomialSection (0, 1, 0)
  have h_even : Function.Even fun z : ℂ ↦ (C.σ ^ 2) (α * z) := fun z ↦ by simp [sigma_neg]
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ,
      C.IsIntegralEvenExpansion (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) R :=
    C.exists_polynomial_of_even (C.comp_mul_mem_sections h_isog h_sec) (h_int.comp_isogeny h_isog)
      h_even
  refine ⟨R, hR.norm_coeff_le_one, ?_,
    by rw [← hR.taylorVia_eq, taylorVia, taylorVia, taylorAtZero_comp_mul, rescale_map]⟩
  -- At `t / α` the torsion value of `σ(α z) ^ 2` is that of `σ ^ 2` at `t`, which is a unit.
  let m (i : ℕ) : ℂ := C.torsionValue (2 * ν) (C.monomialSection (2 * ν - 2 * i, i, 0)) (C.t / α)
  have h_value : C.torsionValue 2 (C.σ ^ 2) C.t =
      ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := calc
    _ = C.torsionValue (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) (C.t / α) := by
      rw [C.torsionValue_comp_isogeny h_isog, mul_div_cancel₀ C.t hα₀]
    _ = ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := by
      simp only [m, torsionValue_eq, hR.eq_sum, Nat.mul_div_cancel_left ν two_pos,
        Finset.sum_mul, mul_assoc]
  -- The monomials have integral torsion values, so the largest term has a unit coefficient.
  have hm (i : ℕ) (hi : i ≤ ν) : ‖ιₚ (m i)‖ ≤ 1 := by
    have h_deg : monomialDeg (2 * ν - 2 * i, i, 0) = 2 * ν := by grind
    simpa only [h_deg] using C.hasIntegralValues_monomialSection (2 * ν - 2 * i, i, 0) _
      (C.isTorsion_t_div hα hα₀ hν)
  obtain ⟨i, hi, h_le⟩ : ∃ i ∈ Finset.range (ν + 1),
      ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ ≤ ‖ιₚ (R.coeff i * m i)‖ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.nonempty_range_add_one _
  have hi_le : i ≤ ν := Finset.mem_range_succ_iff.1 hi
  refine ⟨i, hi_le, (hR.norm_coeff_le_one i).antisymm ?_⟩
  calc
    1 = ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ := by
      rw [← map_sum, ← h_value, C.norm_torsionValue_sigma_sq_t]
    _ ≤ ‖ιₚ (R.coeff i)‖ * ‖ιₚ (m i)‖ := by rwa [← norm_mul, ← map_mul]
    _ ≤ ‖ιₚ (R.coeff i)‖ := mul_le_of_le_one_right (norm_nonneg _) (hm i hi_le)

omit [PrimeSevenModEight d] in
/-- The Taylor series of `σ ^ 2` is `x θ ^ 2`. Here `σ` is the sigma function of the lattice, `θ`
is its normalised twisted translate by `t`, and `x` is the series of `C.translatedX`. -/
lemma taylorVia_sigma_sq :
    taylorVia ιₚ (C.σ ^ 2) = taylorVia ιₚ C.translatedX * taylorVia ιₚ C.θ ^ 2 := by
  rw [taylorVia, C.taylorAtZero_congr (f := C.σ ^ 2) (g := fun z ↦ C.translatedX z * C.θ z ^ 2)
      fun z hz ↦ C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    taylorAtZero_mul (by fun_prop) (by fun_prop), taylorAtZero_pow (by fun_prop), map_mul, map_pow]

/-- Let `α` in the ring of integers `quadInt d` have the norm `ν`. As Taylor series over `ℂ_[p]`,
`θ(α z) = θ ^ ν v` for a series `v ∈ C.integralSeriesRing = 𝒪[[y]]` with the constant coefficient
`1`. Here `θ` is the normalised twisted translate of `σ` by `t`. -/
lemma exists_rescale_theta_eq_pow_mul_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ v ∈ C.integralSeriesRing, constantCoeff v = 1 ∧
      rescale (ιₚ α) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ ν * v := by
  have h_isog : C.IsIsogeny C.periodPair α ν := ⟨C.mul_mem_of_quadInt hα, by rw [hν]⟩
  obtain ⟨v, hv, hθ⟩ := C.exists_rescale_theta_eq_theta_pow_mul (p := p) h_isog
  refine ⟨v, hv, ?_, hθ⟩
  simpa [constantCoeff_rescale, constantCoeff_taylorVia, theta_zero] using
    (congrArg constantCoeff hθ).symm

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.LogTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-- Port shim: the chain rule for substituting a multivariate series without constant term into a
power series. -/
theorem port_pderiv_powerSeries_subst {R σ : Type} [CommRing R]
    {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (g : PowerSeries R) (i : σ) :
    MvPowerSeries.pderiv R i (g.subst a) =
      (PowerSeries.derivative R g).subst a * MvPowerSeries.pderiv R i a := by
  have hs : PowerSeries.HasSubst a := .of_constantCoeff_zero ha
  let Δ : PowerSeries R → MvPowerSeries σ R := fun g ↦
    MvPowerSeries.pderiv R i (g.subst a) -
      (PowerSeries.derivative R g).subst a * MvPowerSeries.pderiv R i a
  have h_add (f h : PowerSeries R) : Δ (f + h) = Δ f + Δ h := by
    simp only [Δ, ← PowerSeries.coe_substAlgHom hs, map_add]; ring
  have h_C (r : R) : Δ (PowerSeries.C r) = 0 := by
    simp only [Δ, ← PowerSeries.coe_substAlgHom hs, map_zero, zero_mul,
      sub_zero, PowerSeries.C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]
  have h_mul (N : ℕ) (h : PowerSeries R) :
      Δ (PowerSeries.X ^ N * h) = a ^ N * Δ h := by
    simp only [Δ, ← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, map_add, map_nsmul,
      PowerSeries.substAlgHom_X, Derivation.leibniz, Derivation.leibniz_pow,
      PowerSeries.derivative_X, smul_eq_mul, mul_one]
    ring
  have h_poly (q : Polynomial R) : Δ q = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, h_add, hp, hq, add_zero]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X, mul_comm, h_mul, h_C, mul_zero]
  suffices h0 : Δ g = 0 from sub_eq_zero.1 h0
  ext e
  obtain ⟨h, hh⟩ : PowerSeries.X ^ (e.degree + 1) ∣
      g - (g.trunc (e.degree + 1) : PowerSeries R) :=
    PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by
      simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hm]
  rw [show g = (g.trunc (e.degree + 1) : PowerSeries R) + PowerSeries.X ^ (e.degree + 1) * h by
    rw [← hh]; ring, h_add, h_poly, zero_add, h_mul, MvPowerSeries.coeff_zero]
  apply MvPowerSeries.coeff_of_lt_order
  refine lt_of_lt_of_le ?_
    ((MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ ha).trans
      (le_self_add.trans MvPowerSeries.le_order_mul))
  exact_mod_cast Nat.lt_succ_self _

/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`: `√-d g''(0)` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

section NegLogTheta

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology _root_.ComplexConjugate

namespace New

/-- If `T(0) = 0`, then the coefficient of `X²` in `f(T)` is `f₁ T₂ + f₂ T₁²`, where `f_n` and
`T_n` are the coefficients of `X ^ n` in `f` and `T`. -/
lemma coeff_two_subst {p : ℕ} [Fact p.Prime] {T f : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) :
    coeff 2 (f.subst T) = coeff 1 f * coeff 2 T + coeff 2 f * coeff 1 T ^ 2 := by
  -- Only the powers `T` and `T ^ 2` contribute to degree two.
  have h_sq : coeff 2 (T ^ 2) = coeff 1 T ^ 2 := by
    simp [sq, coeff_mul, Finset.Nat.antidiagonal_succ, hT₀]
  have h_pow (n : ℕ) (hn₁ : n ≠ 1) (hn₂ : n ≠ 2) : coeff 2 (T ^ n) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_one]
    · exact X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hT₀) n) 2 (by omega)
  rw [coeff_subst' (.of_constantCoeff_zero' hT₀), finsum_eq_sum_of_support_subset _ (s := {1, 2}),
    Finset.sum_pair (by norm_num), pow_one, h_sq, smul_eq_mul, smul_eq_mul]
  intro n hn
  by_contra h_not
  simp_all

/-- If an element `f` of the ring `B = 𝒪[[T]]` of integral power series in `T = X + ⋯` has no
linear term, then its coefficient of `X²` is its coefficient of `T²`, so it is integral. -/
lemma IsSeriesGenerator.norm_coeff_two_le_one {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧}
    {T f : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) (hf : f ∈ B) (hf₁ : coeff 1 f = 0) : ‖coeff 2 f‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  rw [coeff_one_subst hB.constantCoeff_eq_zero, hB.coeff_one, mul_one] at hf₁
  rw [coeff_two_subst hB.constantCoeff_eq_zero, hf₁, hB.coeff_one, zero_mul, zero_add, one_pow,
    mul_one]
  exact mem_range_seriesToCp.1 ⟨g, rfl⟩ 2

/-- For a series `g` without constant term, `exp g * exp (-g) = 1`. -/
lemma expSubst_mul_expSubst_neg_eq_one {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : expSubst g * expSubst (-g) = 1 := by
  have h_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg₀, neg_zero]
  rw [← expSubst_add _ hg₀ h_neg, add_neg_cancel, expSubst, subst_zero_eq_C_constantCoeff,
    constantCoeff_exp, map_one, map_one]

/-- For a series `g` without constant term and a natural number `n`, `exp (n g) = (exp g) ^ n`. -/
lemma expSubst_natCast_smul_eq_pow {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) (n : ℕ) : expSubst ((n : ℂ_[p]) • g) = expSubst g ^ n := by
  rw [expSubst, ← subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero' hg₀),
    ← exp_pow_eq_rescale_exp, subst_pow (.of_constantCoeff_zero' hg₀)]

end New

end NegLogTheta

/-! ## The constant coefficient in one variable -/

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.ModelFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The holomorphic model function and discrete series coefficients in the holomorphic chamber

For signs `ε` on the indices and weights `u τ`, the model function `New.holMinorsPi ε u` is a
product over τ of quotients of products of principal minors `New.weightMinors` with weights
`u τ + c τ` and `c τ`. Here `c τ` is a large constant on the indices of sign `1` and zero elsewhere.
In the main results the order `o` puts the signs `1` first and each weight `u τ` is K-dominant for
it. With the indices numbered `1, …, n` along `o` and `u τ (n + 1) = 0`, each quotient is then the
product of the leading minors of size `i` to the powers `u τ i - u τ (i + 1)`, and the model
function is holomorphic of weight `u` (`New.IsHolOfWeight`). Let `w` be a K-dominant weight that
jumps up by at least `γ > 500 n³ + A + n + 1` from the first block to the second, where `n` stands
for the number of indices and `A` is a given natural number. Then the discrete series coefficient of
the parameter `2 w + 2 ρ` (`New.twoRho`) is the model function `New.holMinors ε w`.

## Main definitions and results

* `New.isHolOfWeight_holMinorsPi`: `New.holMinorsPi ε u` is holomorphic of weight `u`.
* `New.IsHolOfWeight.circle_mean_holMinorsPi`: for `F` holomorphic of weight `u`, the mean over
  `|s| = 1` of `F (diag (s ^ o) * h)` divided by the character of weight `u` is
  `New.holMinorsPi ε u h * F 1`.
* `New.IsHolOfWeight.integral_mul_conj_holMinorsPi`: the reproducing formula
  `∫ F * conj m = (∫ |m|²) * F 1` for `m = New.holMinorsPi ε u`, if `F * conj m` is integrable.
* `New.IsHolOfWeight.eq_holMinorsPi_mul`: if `F g⁻¹ = conj (F g)`, then `F` is `F 1` times the model
  function.
* `New.dsCoeff_eq_holMinors`: for `w` as above, the parameter `2 w + 2 ρ` has gap `500 n³ + A`, and
  its coefficient `New.HCParam.dsCoeff` equals `New.holMinors ε w` on the unitary group. For the
  proof write a `g` near `1` as `x' * a * x` with `a` block diagonal and `x' - 1`, `x - 1` in the
  corner blocks; neither side sees `x'` and `x`, both agree at `a`, and both are analytic.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J = diag(ε).
* `New.IsHolOfWeight`: The function F on U(diag ε)^Φ extends analytically to products h b with b
  invertible and triangular for the order o, and the extension is the character of weight u at b
  times F(h). Optional signs ε' restrict h and b to block diagonal matrices; the default ε' = 1 is
  no restriction.
* `New.IsPosFirstOrder`, `New.IsKDominant`: The order o has distinct values and puts the signs +1
  first; the weight w satisfies w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

/-! ## Holomorphy of the model function, circle mean and reproducing formula -/

section HolomorphicMinor

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteSeries _root_.Int _root_.Finset.Int _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.Circle _root_.Circle

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ} {Φ : Type}
  {F : (Φ → USign ε) → ℂ} [Fintype Φ] {u : Φ → n → ℤ}

@[simp]
theorem holMinorsPi_one : holMinorsPi ε u 1 = 1 := by simp [holMinorsPi, holMinors]

end HolomorphicMinor

/-!
## Discrete series coefficients in the holomorphic chamber

Parameters are doubled, `l = 2 λ`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.LocalCorrespondence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fischer end GRHReadable.New.Fischer
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of joint harmonics, Howe's argument and the local theta correspondence

This file works in the polynomial (Fock) model of a dual pair of unitary groups. For matching
parameters, a joint harmonic is built as a product of minors along layers. For an oscillator pair,
the projection of a joint harmonic by the discrete series kernel is then nonzero, is fixed by
`π'(f)` for functions `f` that reproduce the kernel of the second group, and generates all projected
polynomial vectors under bump functions of the second group.

## Main definitions and results

* `New.IsLayering`: finitely many layers, each a list of rows paired with columns, of weight `ν`.
* `New.IsMatch.isLayering`: for matching parameters (`New.IsMatch`) the sets of variables
  `New.FockDualPair.Layer` are layers of weight `New.HCParam.lowestKType l`.
* `New.IsMatch.exists_isJointHarmonic`: hence a joint harmonic (`New.IsJointHarmonic`) exists.
* `New.IsJointHarmonic.howe_argument`: in the polynomial (Fock) model with its row action
  `T.oscRows` and column action `T.swap.oscRows`, a subspace that is stable under the columns,
  contains a joint harmonic (`New.IsJointHarmonic`) and contains certain images of the row operators
  is the whole space.
* `New.OscillatorPair.re_inner_integratedRep_pos`: for a joint harmonic `Φ` and `Φ₁ = π(e_λ) Φ`,
  with `e_λ` the discrete series kernel, `⟨Φ, Φ₁⟩` has positive real part.
* `New.OscillatorPair.integratedRep_integratedRep_eq_self`: `π'(f) Φ₁ = Φ₁` for every `f` of
  suitable decay that reproduces `e_λ'`; the proof compares the Casimir operators of the two groups
  on `Φ` and uses `New.integratedRep_fix_of_isKHighest`.
* `New.OscillatorPair.exists_bump_integratedRep_eq`: every `π(e_λ) P` is obtained from `Φ₁` by a
  bump function of the second group; the proof rests on `New.IsJointHarmonic.howe_argument`.

Notions from other files:
* `New.HCParam.IsKHighest`: each matrix unit `E a a` acts on `x` by `ν a`, and `x` is killed by the
  compact raising operators, the `E a b` with `ε a = ε b` and `l b < l a`.
* `New.IsJointHarmonic`: `l` and `l'` match (`New.IsMatch`), and `Φ ≠ 0` is highest for rows and
  columns, of the weights of the two lowest `K`-types, and harmonic along rows and columns.
* `New.OscillatorPair`: two commuting oscillator representations on one Fock space, one acting on
  the rows and one on the columns.
* `New.pairSign`: the sign `σ * ε r * ε' c` of the variable in row `r` and column `c`, with
  `σ = T.globalSign`; `T.varSign (r, c)` is this sign.
* `New.FockDualPair.IsMatchedPair`: the row `r` is matched with the column `c`: with `n = card R`,
  `n' = card C`, `γ = T.rowShift`, `γ' = T.columnShift` and `a = l r - 2γ + n'`, one
  has `a = -(l' c - 2γ' + n)` and `|n - n'| < σ * ε r * ε' c * a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.

## Relation to the literature

Known result: Theta correspondence of discrete series for real unitary dual pairs, with joint
harmonics. Only matched parameters with large gaps on Fock space are treated. The joint harmonic
exists and is unique up to scalar, and its projection is fixed by the partner's `π'(f)` for every
`f` of suitable decay that reproduces the partner's discrete series kernel. The projection of every
polynomial vector is a compactly supported smoothing, under the second group, of the projected joint
harmonic. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, First occurrence for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999)
636-657, Theorem 2.7.
-/

/-!
## Products of minors along layers and existence of joint harmonics

Existence of joint harmonics in the Fock model `T` of a dual pair of unitary groups. Polynomials in
the variables `X (T.varEquiv (r, c))` carry two actions. `New.FockDualPair.oscRows` is an action of
`gl R` (rows `r`, signs `ε`). `New.FockDualPair.vacuumWeight` is the weight of the vacuum `1`.
`New.FockDualPair.IsTermwiseHarmonic` forbids, in a monomial, two variables in one column from rows
of opposite signs; for `T.swap` it is the same with rows and columns exchanged.

A matched pair (row `r`, column `c`) occurs in `|New.FockDualPair.relWeight l r|` layers, one at
each level below that number. The signs cut the variables into four quadrants; the layers of one
pair of signs are nested and give the leading minors of that quadrant.
-/

section JointHarmonicExists

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Fischer

variable {L : Type*} [Fintype L] {I : L → Type} [∀ t : L, Fintype (I t)]
  [∀ t : L, DecidableEq (I t)] {R C : Type} [Fintype C] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {ι : Type} [Fintype ι] {T : FockDualPair ε ε' ι} {l ν : HCParam ε}
  {l' ν' : HCParam ε'} {ρ : (t : L) → I t → R} {κ : (t : L) → I t → C}

/-- A derivation of a polynomial ring sends a finite product to the sum of the products in which
one factor is replaced by its derivative. -/
theorem derivation_apply_prod {α : Type*} [DecidableEq α]
    (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ)) (s : Finset α)
    (f : α → MvPolynomial R ℂ) :
    D (s.prod f) = ∑ i ∈ s, s.prod (update f i (D (f i))) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h_tail : ∀ i ∈ s, (cons a s ha).prod (update f i (D (f i))) =
        f a * s.prod (update f i (D (f i))) := fun i hi ↦ by grind
    calc D ((cons a s ha).prod f) = D (f a) * s.prod f + f a * D (s.prod f) := by
          simp [prod_cons, D.leibniz, mul_comm, add_comm, -cons_eq_insert]
      _ = D (f a) * s.prod f + ∑ i ∈ s, f a * s.prod (update f i (D (f i))) := by rw [ih, mul_sum]
      _ = ∑ i ∈ cons a s ha, (cons a s ha).prod (update f i (D (f i))) := by
          rw [sum_cons, prod_cons, update_self, prod_update_of_notMem ha, sum_congr rfl h_tail]

/-- If a derivation `D` acts on the columns of each matrix `M t` of polynomials through the matrix
`N t` (column `i` goes to `∑ j, N t i j •` column `j`), then it multiplies `∏ t, det (M t)` by
the sum of the traces of the `N t`. -/
theorem derivation_prod_det (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ))
    (N M : (t : L) → Matrix (I t) (I t) (MvPolynomial R ℂ))
    (h_col : ∀ (t : L) (i k : I t), D (M t k i) = ∑ j : I t, N t i j • M t k j) :
    D (∏ t : L, det (M t)) = (∑ t : L, ∑ i : I t, N t i i) * ∏ t : L, det (M t) := by
  -- Each determinant is an eigenvector of `D` with eigenvalue the trace of `N t`; by the Leibniz
  -- rule the eigenvalues add up on the product.
  have h_det {t : L} : D (M t).det = ∑ i : I t, N t i i • (M t).det := by
    -- Expanding the determinant, `D` acts on one column at a time; replacing column `i` by a
    -- combination of the columns scales the determinant by `N t i i`.
    calc D (M t).det = ∑ i, ((M t).updateCol i fun k : I t ↦ ∑ j : I t, N t i j • M t k j).det := by
          simp +contextual [det_apply', updateCol, update_apply, mul_sum, derivation_apply_prod,
            h_col, sum_comm (α := I t)]
      _ = ∑ i : I t, N t i i • (M t).det := by simp only [det_updateCol_sum]
  induction (univ : Finset L) using cons_induction with
  | empty => simp
  | cons t s ht ih =>
    simp only [prod_cons, D.leibniz, ih, h_det, sum_cons, _root_.smul_eq_mul, ← sum_mul]
    ring

variable [DecidableEq R]

/-- Finitely many layers `t`, each pairing distinct rows `ρ t` with columns `κ t`. Layers that share
a row have columns of one sign. With each of its rows a layer contains all rows of the same sign as
that row that lie further out in `l` than it, in the direction given by the sign
`New.FockDualPair.varSign` of its variable in that layer. The total weight is `ν`. -/
structure IsLayering (T : FockDualPair ε ε' ι) (l ν : HCParam ε) (ρ : (t : L) → I t → R)
    (κ : (t : L) → I t → C) : Prop where
  /-- The rows of a layer are distinct. -/
  injective (t : L) : Injective (ρ t)
  /-- Two layers (possibly the same) that share a row have all their columns of one sign. -/
  sign_eq (t u : L) (i : I t) (j : I u) (k : I t) (m : I u) :
      ρ t i = ρ u j → ε' (κ t k) = ε' (κ u m)
  /-- A layer with the row `ρ t i` has every row `r` of the same sign with `l r > l (ρ t i)` if
  `New.FockDualPair.varSign` is `1` at `(ρ t i, κ t i)`, with `l r < l (ρ t i)` if it is `-1`. -/
  closed (t : L) (i : I t) (r : R) :
      ε r = ε (ρ t i) → 0 < T.varSign (ρ t i, κ t i) * (l r - l (ρ t i)) → ∃ j : I t, ρ t j = r
  /-- The weight `ν r` is that of the vacuum plus the signs `New.FockDualPair.varSign` at the pairs
  `(r, κ t i)`, over all `(t, i)` with row `ρ t i = r`. -/
  weight_eq (r : R) :
      ν r = T.vacuumWeight (ε r) + ∑ t : L, ∑ i : I t with ρ t i = r, (T.varSign (r, κ t i)).1

omit [Fintype ι] in
/-- Let `(ρ, κ)` be layers and let `P` be the product of their minors, with the matrices transposed.
If `a = b`, or `a` has the sign of `b` and lies further out than `b` in the direction `s`, then the
polarisation `∑ X (a, c) * ∂P/∂X (b, c)`, over the columns `c` where the variable `(b, c)` has sign
`s`, is `P` times the number of `(t, i)` with `ρ t i = a = b` and `T.varSign (b, κ t i) = s`. -/
theorem IsLayering.polarisation_prod_det (H : IsLayering T l ν ρ κ) {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ)
    (a b : R) (s : ℤˣ) (hε : ε a = ε b) (hab : a = b ∨ s * l b < s * l a) :
    T.polarisation P a b s =
      (∑ t : L, ∑ i : I t,
        if ρ t i = b ∧ ρ t i = a ∧ T.varSign (b, κ t i) = s then 1 else 0) * P := by
  classical
  -- The polarisation is a derivation, so `derivation_prod_det` applies.
  let D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
    .mk' (∑ c with T.varSign (b, c) = s,
        (X (T.varEquiv (a, c)) : MvPolynomial ι ℂ) • (_root_.MvPolynomial.pderiv (T.varEquiv (b, c))).toLinearMap)
      (by simp [mul_sum, ← sum_add_distrib, mul_add, mul_left_comm])
  -- In each layer `D` sends row `b` to row `a` or to zero, and kills the other rows.
  have hD (t : L) (i k : I t) : D (X (T.varEquiv (ρ t i, κ t k))) =
      ∑ j : I t, (if ρ t i = b ∧ ρ t j = a ∧ T.varSign (b, κ t i) = s
        then (1 : MvPolynomial ι ℂ) else 0) • X (T.varEquiv (ρ t j, κ t k)) := by
    have h_col_sign : ε' (κ t k) = ε' (κ t i) := H.sign_eq t t i i k i rfl
    obtain ⟨j, rfl⟩ | ha := em (∃ j : I t, ρ t j = a)
    · simp [D, (H.injective t).eq_iff, pairSign, h_col_sign, Pi.single_apply, ite_and]
    · -- row `a` is missing, so by `H.closed` row `b` is missing too or has the wrong sign
      have h_wrong_sign : ρ t i = b → T.globalSign * ε b * ε' (κ t i) ≠ s := fun hb hs ↦ hab.elim
        (fun h_eq ↦ ha ⟨i, hb.trans h_eq.symm⟩) fun h_out ↦
          ha (H.closed t i a (by rw [hb, hε]) (by simpa [hb, hs, pairSign, mul_sub] using h_out))
      simp +contextual [D, pairSign, Pi.single_apply, ite_and, not_exists.1 ha, h_col_sign,
        h_wrong_sign]
  simpa [D, hP, FockDualPair.polarisation, -sum_boole] using
    derivation_prod_det D _ (fun t : L ↦ (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ) hD

variable [Fintype R]

omit [Fintype ι] in
/-- Let `(ρ, κ)` be a layering of weight `ν` for `l`: finitely many layers `t`, each pairing
distinct rows `ρ t` with columns `κ t`, such that layers sharing a row have columns of one sign,
each layer contains with each of its rows all rows of the same sign lying further out in `l` in the
direction of the sign of its variable, and the total weight is `ν`. The product `P` over `t` of the
minors of the variables with rows `ρ t` and columns `κ t`, written here with the transposed
matrices, is `K`-highest of weight `ν` for the row action `T.oscRows` and `l`. Also, no monomial of
`P` has two variables in one row whose columns have opposite signs. -/
theorem IsLayering.isKHighest_and_isTermwiseHarmonic (H : IsLayering T l ν ρ κ)
    {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ) :
    l.IsKHighest T.oscRows ν P ∧ T.swap.IsTermwiseHarmonic P := by
  classical
  -- By `oscRows_E_eq_polarisation_sub` the compact matrix unit `E a b` is the polarisation for
  -- `a, b, 1` minus the one for `b, a, -1`, plus the weight of the vacuum if `a = b`. Both
  -- polarisations act on `P` by scalars (`IsLayering.polarisation_prod_det`).
  refine ⟨⟨fun a ↦ ?_, fun a b hε hl ↦ ?_⟩, fun a b c hε ↦ ?_⟩
  · -- weight: the two counts differ by the sum of signs in `H.weight_eq`
    have h_sign (t : L) (i : I t) :
        ((if ρ t i = a then if T.varSign (a, κ t i) = 1 then 1 else 0 else 0) -
            if ρ t i = a then if T.varSign (a, κ t i) = -1 then 1 else 0 else 0 :
            MvPolynomial ι ℂ) =
          MvPolynomial.C (if ρ t i = a then ((T.varSign (a, κ t i)).1 : ℂ) else 0) := by
      split_ifs <;> simp_all [Int.units_ne_iff_eq_neg]
    -- so the difference of the two counts is the sum of the signs
    rw [oscRows_E_eq_polarisation_sub rfl, H.polarisation_prod_det hP a a 1 rfl (.inl rfl),
      H.polarisation_prod_det hP a a (-1) rfl (.inl rfl), ← sub_mul]
    simp [← sum_sub_distrib, sum_filter, h_sign, ite_and, -sum_boole, H.weight_eq, ← C_mul',
      ← add_mul, add_comm]
  · -- raising operators: `a ≠ b`, so both counts vanish
    have hne : a ≠ b := fun h ↦ hl.ne (by rw [h])
    simp +contextual [oscRows_E_eq_polarisation_sub hε, hne, hne.symm, ite_and,
      H.polarisation_prod_det hP a b 1 hε (.inr (by simpa using hl)),
      H.polarisation_prod_det hP b a (-1) hε.symm (.inr (by simpa using hl))]
  · have h_absent (x : R × C) (hx : ∀ (t : L) (i j : I t), (ρ t i, κ t j) ≠ x) :
        _root_.MvPolynomial.pderiv (T.varEquiv x) P = 0 := by
      simp [hP, hx, derivation_prod_det _ 0]
    change _root_.MvPolynomial.pderiv (T.varEquiv (c, a)) (_root_.MvPolynomial.pderiv (T.varEquiv (c, b)) P) = 0
    -- by `H.sign_eq` one of the variables `(c, a)`, `(c, b)` does not occur
    by_cases h_occurs : ∃ (t : L) (i j : I t), (ρ t i, κ t j) = (c, b)
    · obtain ⟨t, i, j, h_eq⟩ := h_occurs
      rw [pderiv_comm, h_absent (c, a) fun u k m h_eq' ↦ hε (by grind [H.sign_eq u t k i m j]),
        map_zero]
    · rw [h_absent (c, b) fun t i j h_eq ↦ h_occurs ⟨t, i, j, h_eq⟩, map_zero]

omit [Fintype ι] in
/-- Let `(ρ, κ)` be layers of weight `ν` for the rows and `(κ, ρ)` layers of weight `ν'` for the
columns. Then the product over `t` of the minors of the variables with rows `ρ t` and columns `κ t`
is nonzero, highest of weight `ν` for the rows and `ν'` for the columns, and harmonic both ways. -/
theorem IsLayering.isJointHighest_prod_det (H : IsLayering T l ν ρ κ)
    (h_swap : IsLayering T.swap l' ν' κ ρ) :
    T.IsJointHighest l l' (∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j))))
      ν ν' := by
  set P : MvPolynomial ι ℂ := ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))
    with hP
  have h_ne : P ≠ 0 := by
    -- Each minor is the generic determinant with its variables renamed injectively.
    have h_inj (t : L) : Injective (T.varEquiv ∘ Prod.map (ρ t) (κ t)) :=
      T.varEquiv.injective.comp ((H.injective t).prodMap (h_swap.injective t))
    have h_minor (t : L) :
        rename (T.varEquiv ∘ Prod.map (ρ t) (κ t)) (mvPolynomialX (I t) (I t) ℂ).det ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ (h_inj t))).2 (det_mvPolynomialX_ne_zero (I t) ℂ)
    simpa [hP, prod_eq_zero_iff, det_apply] using h_minor
  -- `IsLayering.isKHighest_and_isTermwiseHarmonic` applies to the columns as it stands, and to the
  -- rows after transposing the minors.
  obtain ⟨h_col_highest, h_col_harmonic⟩ := h_swap.isKHighest_and_isTermwiseHarmonic hP
  obtain ⟨h_row_highest, h_row_harmonic⟩ :=
    H.isKHighest_and_isTermwiseHarmonic (P := P) (by simp only [hP, det_transpose])
  exact ⟨h_ne, h_col_highest, h_col_harmonic, h_row_highest, h_row_harmonic⟩

omit [Fintype ι] in
/-- Version of `IsLayering.isJointHighest_prod_det` for a polynomial `P` that is given as the
product of the minors: `P` is nonzero, highest of weight `ν` for the rows and `ν'` for the columns,
and harmonic both ways. -/
theorem IsLayering.isJointHighest_of_eq_prod_det (H : IsLayering T l ν ρ κ)
    (h_swap : IsLayering T.swap l' ν' κ ρ) {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))) :
    T.IsJointHighest l l' P ν ν' := by
  subst hP
  exact H.isJointHighest_prod_det h_swap

omit [DecidableEq R] [DecidableEq C] [Fintype ι] in
/-- Let the parameters `l` and `l'` match: each row and each column is either matched, that is, its
centred parameter (`l r - 2 γ + card C` for a row) is large and opposite to that of its partner, or
has a small one. Then a row `r` of nonzero weight `T.relWeight l r` (the lowest `K`-type relative to
the vacuum) is matched with a column `c`, and the weight has the sign of the variable `(r, c)`. -/
theorem IsMatch.exists_isMatchedPair_of_relWeight_ne_zero (hm : IsMatch T l l') {r : R}
    (h_ne : T.relWeight l r ≠ 0) :
    ∃ c : C, T.IsMatchedPair l l' r c ∧ T.varSign (r, c) = (T.relWeight l r).sign := by
  obtain ⟨c, h_pair⟩ | h_free := hm.left r
  · have h_large : (Fintype.card C - Fintype.card R : ℤ) <
        T.varSign (r, c) * T.centredParam l r := by
      linarith [h_pair.right, neg_le_abs (Fintype.card R - Fintype.card C : ℤ)]
    have h_sign : 0 ≤ T.varSign (r, c) * T.relWeight l r :=
      hm.sign_mul_relWeight_nonneg r (T.varSign (r, c)) h_large
    refine ⟨c, h_pair, ?_⟩
    obtain h_var | h_var := Int.units_eq_one_or (T.varSign (r, c)) <;> rw [h_var] at h_sign ⊢ <;>
      grind [Units.val_neg, val_one]
  · -- an unmatched row has weight both `≥ 0` and `≤ 0`
    have h_nonneg : 0 ≤ T.relWeight l r := by
      simpa using hm.sign_mul_relWeight_nonneg r 1 (by simp; linarith [abs_lt.1 h_free])
    have h_nonpos : T.relWeight l r ≤ 0 := by
      simpa using hm.sign_mul_relWeight_nonneg r (-1) (by simp; linarith [abs_lt.1 h_free])
    exact absurd (h_nonpos.antisymm h_nonneg) h_ne

omit [DecidableEq R] [DecidableEq C] [Fintype ι] in
/-- Let the row `r` be matched with the column `c` and have nonzero weight `T.relWeight l r`. A row
`r'` of the same sign that lies further out in `l`, in the direction of the sign of the variable
`(r, c)`, is matched with a column of the sign of `c`, and its weight is at least as large in
absolute value. -/
theorem IsMatch.exists_isMatchedPair_of_outer (hm : IsMatch T l l') {r r' : R} {c : C}
    (h_pair : T.IsMatchedPair l l' r c) (h_ne : T.relWeight l r ≠ 0) (h_row : ε r' = ε r)
    (h_out : 0 < T.varSign (r, c) * (l r' - l r)) :
    ∃ c' : C, T.IsMatchedPair l l' r' c' ∧ ε' c' = ε' c ∧
      (T.relWeight l r).natAbs ≤ (T.relWeight l r').natAbs := by
  -- The highest weight of the lowest `K`-type is dominant for the order of `l`.
  have h_dom : ∀ a b : R, ε a = ε b → l b < l a → l.lowestKType b ≤ l.lowestKType a := by
    simpa [IsKDominant] using hm.hasGap_row.isKDominant_lowestKType
  obtain ⟨c₀, h_pair₀, h_sign⟩ := hm.exists_isMatchedPair_of_relWeight_ne_zero h_ne
  obtain rfl : c₀ = c := hm.col_eq_of_isMatchedPair h_pair₀ h_pair
  -- By `h_dom` the weight moves in the direction of its sign.
  have h_mono : T.varSign (r, c₀) * T.relWeight l r ≤ T.varSign (r, c₀) * T.relWeight l r' := by
    grind [h_dom r r', h_dom r' r]
  have h_same_sign : (T.relWeight l r').sign = (T.relWeight l r).sign := by grind
  obtain ⟨c', h_pair', h_sign'⟩ :=
    hm.exists_isMatchedPair_of_relWeight_ne_zero (r := r') (by grind)
  have h_var : T.varSign (r', c') = T.varSign (r, c₀) :=
    Units.ext (h_sign'.trans (h_same_sign.trans h_sign.symm))
  exact ⟨c', h_pair', by simpa [pairSign, h_row] using h_var, by grind⟩

namespace FockDualPair

variable (T) (s : Equiv.Perm (ℤˣ × ℤˣ)) (w : ι → ℕ) (t : Fin (univ.sup w) × ℤˣ × ℤˣ)

/-- The layer `t` for the heights `w` of the variables. Here `t` is a level below the largest height
together with a pair of signs. The layer consists of the variables of height above that level whose
signs `(ε r, ε' c)`, for row `r` and column `c`, are sent to that pair by `s`. -/
abbrev Layer : Type :=
  {x : ι // t.1 < w x ∧ s ((T.varEquiv.symm x).map ε ε') = t.2}

/-- The row of a variable of the layer `t`. -/
def layerRow (x : T.Layer s w t) : R := (T.varEquiv.symm x).1

/-- The column of a variable of the layer `t`. -/
def layerCol (x : T.Layer s w t) : C := (T.varEquiv.symm x).2

variable {T s w t}

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem varEquiv_layerRow_layerCol (x : T.Layer s w t) :
    T.varEquiv (T.layerRow s w t x, T.layerCol s w t x) = x :=
  T.varEquiv.apply_symm_apply x

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem sign_layerCol_eq (x y : T.Layer s w t) :
    ε' (T.layerCol s w t x) = ε' (T.layerCol s w t y) :=
  congrArg Prod.snd (s.injective (x.property.right.trans y.property.right.symm))

end FockDualPair

omit [DecidableEq C] in
/-- Let `l = 2λ`, `l' = 2λ'` match (`IsMatch`): with `n = card R` and `n' = card C` both have gap
`500(n+n')³`, and with `ξ r = λ r − γ + n'/2` and `ξ' c = λ' c − γ' + n/2`, rows and columns pair
off as `ξ r = −ξ' c` with `σ ε r ε' c ξ r > |n−n'|/2`, the rest having small `|ξ|`. Let the height
`w` of the variable of `(r, c)` be `|T.relWeight l r|` (row-`r` entry of the lowest `K`-type minus
the vacuum weight) if `(r, c)` is matched, and `0` otherwise. Then the layers, with rows
`T.layerRow s w` and columns `T.layerCol s w`, form an `IsLayering` of weight `l.lowestKType`. The
permutation `s` of the pairs of signs lets the rows and the columns use the same layers. -/
theorem IsMatch.isLayering (hm : IsMatch T l l') (s : Equiv.Perm (ℤˣ × ℤˣ)) (w : ι → ℕ)
    (hw : ∀ (r : R) (c : C),
      w (T.varEquiv (r, c)) = if T.IsMatchedPair l l' r c then (T.relWeight l r).natAbs else 0) :
    IsLayering T l l.lowestKType (T.layerRow s w) (T.layerCol s w) := by
  -- The variable `(r, c)` lies in a layer of level `m` exactly when the pair is matched and
  -- `m < |T.relWeight l r|`.
  have h_level (r : R) (c : C) (m : ℕ) :
      m < w (T.varEquiv (r, c)) ↔ T.IsMatchedPair l l' r c ∧ m < (T.relWeight l r).natAbs := by
    grind
  have h_mem {t : Fin (univ.sup w) × ℤˣ × ℤˣ} (x : T.Layer s w t) {r : R}
      (h_row : T.layerRow s w t x = r) :
      T.IsMatchedPair l l' r (T.layerCol s w t x) ∧ t.1 < (T.relWeight l r).natAbs := by
    rw [← h_level, ← h_row, FockDualPair.varEquiv_layerRow_layerCol]
    exact x.property.left
  -- Variables of layers with the same row have the same column, so they are equal.
  have h_col {t u : Fin (univ.sup w) × ℤˣ × ℤˣ} {x : T.Layer s w t} {y : T.Layer s w u}
      (h_row : T.layerRow s w t x = T.layerRow s w u y) :
      T.layerCol s w t x = T.layerCol s w u y :=
    hm.col_eq_of_isMatchedPair (h_mem x h_row).left (h_mem y rfl).left
  have h_var {t u : Fin (univ.sup w) × ℤˣ × ℤˣ} {x : T.Layer s w t} {y : T.Layer s w u}
      (h_row : T.layerRow s w t x = T.layerRow s w u y) : (x : ι) = y := by
    grind [FockDualPair.varEquiv_layerRow_layerCol]
  refine ⟨fun t x y h_row ↦ Subtype.ext (h_var h_row), fun t u x y x' y' h_row ↦ by
    rw [FockDualPair.sign_layerCol_eq x' x, h_col h_row, FockDualPair.sign_layerCol_eq y y'],
    ?_, fun r ↦ ?_⟩
  · -- A row further out is matched with a column of the same sign and reaches the same level.
    intro t x r' h_row h_out
    obtain ⟨h_pair, h_lt⟩ := h_mem x rfl
    obtain ⟨c', h_pair', h_sign, h_le⟩ :=
      hm.exists_isMatchedPair_of_outer h_pair (by lia) h_row h_out
    exact ⟨⟨T.varEquiv (r', c'), (h_level r' c' t.1).2 ⟨h_pair', h_lt.trans_le h_le⟩, by
      simpa [h_row, h_sign, FockDualPair.layerRow, FockDualPair.layerCol, Prod.map] using
        x.property.right⟩,
      by simp [FockDualPair.layerRow]⟩
  · -- The indices with row `r` correspond, by their level, to the numbers below
    -- `|T.relWeight l r|`, and each adds the sign of `T.relWeight l r`.
    trans T.vacuumWeight (ε r) + ∑ _m ∈ range (T.relWeight l r).natAbs, (T.relWeight l r).sign
    · rw [sum_const, card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs, add_sub_cancel]
    rw [add_right_inj, sum_sigma', eq_comm]
    refine sum_of_injOn (fun ⟨t, _⟩ ↦ (t.1 : ℕ)) ?_ ?_ ?_ ?_
    · -- the level determines the index
      rintro ⟨t, x⟩ hx ⟨u, y⟩ hy h_eq
      simp only [Finset.mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hx hy
      have h_xy : (x : ι) = y := h_var (hx.trans hy.symm)
      obtain rfl : t = u :=
        Prod.ext (Fin.ext h_eq) (by rw [← x.property.right, ← y.property.right, h_xy])
      rw [Subtype.ext h_xy]
    · -- the level lies below `|T.relWeight l r|`
      exact fun ⟨t, x⟩ hx ↦ by simpa using (h_mem x (r := r) (by simpa using hx)).right
    · -- every level below `|T.relWeight l r|` occurs, at the column matched with `r`
      intro m h_range h_missing
      obtain ⟨c, h_pair, -⟩ :=
        hm.exists_isMatchedPair_of_relWeight_ne_zero (r := r) (by grind)
      have h_height : m < w (T.varEquiv (r, c)) := (h_level r c m).2 ⟨h_pair, mem_range.1 h_range⟩
      let x : T.Layer s w (⟨m, h_height.trans_le (le_sup (mem_univ _))⟩, s (ε r, ε' c)) :=
        ⟨T.varEquiv (r, c), h_height, by simp⟩
      have h_row : T.layerRow s w _ x = r := by simp [x, FockDualPair.layerRow]
      exact absurd ⟨⟨_, x⟩, by simpa using h_row, rfl⟩ h_missing
    · -- the sign of the variable is that of the weight
      rintro ⟨t, x⟩ hx
      obtain ⟨h_pair, h_lt⟩ := h_mem x (r := r) (by simpa using hx)
      obtain ⟨c, h_pair', h_sign⟩ := hm.exists_isMatchedPair_of_relWeight_ne_zero (r := r) (by lia)
      rwa [hm.col_eq_of_isMatchedPair h_pair' h_pair] at h_sign

/-- If the parameters `l = 2λ`, `l' = 2λ'` match, there is a joint harmonic. With `n = card R` and
`n' = card C`, matching means that both have gap `500(n+n')³`, and the entries
`ξ r = λ r − γ + n'/2`, `ξ' c = λ' c − γ' + n/2` pair off as `ξ r = −ξ' c` with
`σ ε r ε' c ξ r > |n−n'|/2`, the rest having small `|ξ|`. A joint harmonic is a nonzero polynomial
that is highest of weights `New.HCParam.lowestKType l` for the rows and
`New.HCParam.lowestKType l'` for the columns, and satisfies `New.FockDualPair.IsTermwiseHarmonic`
along columns and along rows (for `T` and `T.swap`).

This is the existence part of the known correspondence of discrete series by joint harmonics. -/
theorem IsMatch.exists_isJointHarmonic (hm : IsMatch T l l') :
    ∃ Φ : MvPolynomial ι ℂ, IsJointHarmonic T l l' Φ := by
  classical
  -- Take the product of the minors of the layers of `IsMatch.isLayering`. The same layers serve
  -- for the columns, with the two signs exchanged.
  let w : ι → ℕ := fun x ↦ let (r, c) := T.varEquiv.symm x
    if T.IsMatchedPair l l' r c then (T.relWeight l r).natAbs else 0
  have h_rows (r : R) (c : C) : w (T.varEquiv (r, c)) =
      if T.IsMatchedPair l l' r c then (T.relWeight l r).natAbs else 0 := by simp [w]
  have h_opposite (r : R) (c : C) (h : T.IsMatchedPair l l' r c) :
      (T.relWeight l r).natAbs = (T.swap.relWeight l' c).natAbs := by
    rw [hm.relWeight_eq_neg h, Int.natAbs_neg]
  -- Both sides assign the same height to a variable, as matched weights are opposite.
  have h_cols (c : C) (r : R) : w (T.swap.varEquiv (c, r)) =
      if T.swap.IsMatchedPair l' l c r then (T.swap.relWeight l' c).natAbs else 0 := by
    refine (h_rows r c).trans ?_
    grind [pairSign, int_unit_val_eq_one_or_neg_one, val_mul, Units.val_neg]
  have h_col_layers : IsLayering T.swap l' l'.lowestKType (T.layerCol 1 w) (T.layerRow 1 w) :=
    hm.swap.isLayering (Equiv.prodComm ℤˣ ℤˣ) w h_cols
  exact ⟨_, hm, (hm.isLayering 1 w h_rows).isJointHighest_prod_det h_col_layers⟩

end New

end JointHarmonicExists

/-!
## Howe's argument in Fock space

The proof is an induction on the degree with the Fischer inner product, ending in the uniqueness of
the joint harmonic.
-/

section HoweArgument

open _root_.GRHReadable.New _root_.MvPolynomial _root_.Submodule _root_.Int _root_.GRHReadable.New.Fischer _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.Fock

variable {R C ι : Type} [Fintype R] [Fintype C] {ε : R → ℤˣ} {ε' : C → ℤˣ}
  {T : FockDualPair ε ε' ι} {l : HCParam ε} {l' : HCParam ε'}

omit [Fintype R] in
/-- For rows `a` and `b` with `ε a ≠ ε b`: if row `b` of `Q` has no variable of sign `1`, or row `a`
has none of sign `-1`, then the Laplacian `T.fockLaplacian a b` kills `Q`. It is a sum, over the
columns `c` with `T.varSign (a, c) = -1`, of terms built from `∂/∂X(a,c) ∂/∂X(b,c)`. -/
theorem New.Fischer.fockLaplacian_eq_zero_of_pderiv_eq_zero {Q : MvPolynomial ι ℂ} {a b : R}
    (hab : ε a ≠ ε b)
    (h_pure : (∀ c : C, T.varSign (b, c) = 1 → _root_.MvPolynomial.pderiv (T.varEquiv (b, c)) Q = 0) ∨
      ∀ c : C, T.varSign (a, c) = -1 → _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) Q = 0) :
    T.fockLaplacian a b Q = 0 := by
  rw [FockDualPair.fockLaplacian, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have ha : T.varSign (a, c) = -1 := (Finset.mem_filter.1 hc).2
  have hb : T.varSign (b, c) = 1 := by
    rw [← neg_neg (1 : ℤˣ), ← ha]
    simp [units_ne_iff_eq_neg.1 hab, pairSign]
  suffices _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) (_root_.MvPolynomial.pderiv (T.varEquiv (b, c)) Q) = 0 by
    simpa [glOp, ha, hb, raiseOp, lowerOp]
  rcases h_pure with h_row_b | h_row_a
  · rw [h_row_b c hb, map_zero]
  · rw [pderiv_comm, h_row_a c ha, map_zero]

/-- For matched parameters (each row is matched with a column or has a small centred parameter) and
`l b ≤ l a`, the centred parameter `l b - 2γ + card C` of row `b` is below `card R - card C` or that
of row `a` is above `card C - card R`. -/
theorem New.IsMatch.centredParam_lt_or_lt (hm : IsMatch T l l') {a b : R} (h_le : l b ≤ l a) :
    (Fintype.card C - Fintype.card R : ℤ) < -T.centredParam l b ∨
      (Fintype.card C - Fintype.card R : ℤ) < T.centredParam l a := by
  have h_centred_le : T.centredParam l b ≤ T.centredParam l a := by simpa using h_le
  have h_abs := neg_le_abs (Fintype.card R - Fintype.card C : ℤ)
  obtain ⟨c, -, h_large⟩ | h_free := hm.left a
  · -- Row `a` is matched: its centred parameter, times the sign of the variable, is large.
    rcases int_unit_val_eq_one_or_neg_one (T.varSign (a, c)) with h_sign | h_sign <;>
      rw [h_sign] at h_large
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · exact .inr (by linarith [(abs_lt.1 h_free).1])

variable [Fintype ι]

/-- If `G` does not contain all polynomials of degree at most `j`, then some nonzero one of them is
orthogonal to those in `G` for the Fischer inner product. -/
theorem New.Fischer.perpInDegree_ne_bot {j : ℤ} {G : Submodule ℂ (MvPolynomial ι ℂ)}
    (hj : ¬ polyDegreeLE j ≤ G) : perpInDegree j G ≠ ⊥ := by
  intro h_bot
  have h_split : polyDegreeLE j ⊓ G ⊔ perpInDegree j G = polyDegreeLE j :=
    sup_orthogonal_inf_of_hasOrthogonalProjection inf_le_left
  exact hj (by simpa [h_bot] using h_split)

/-- Let `Q` be highest of the weight `Λ` of the lowest `K`-type for the rows and harmonic for the
columns (each `T.swap.fockLaplacian c d` with `ε' c ≠ ε' d` kills `Q`). If `s` times the centred
parameter `l r - 2γ + card C` of row `r` exceeds `card C - card R`, then `Q` has no variable of sign
`-s` in that row. -/
theorem New.IsMatch.pderiv_eq_zero_of_lt_centredParam [DecidableEq C] [DecidableEq R]
    (hm : IsMatch T l l') {Q : MvPolynomial ι ℂ}
    (h_highest : l.IsKHighest T.oscRows l.lowestKType Q) (h_harm : T.swap.IsLaplaceHarmonic Q)
    (r : R) (s : ℤˣ) (hr : Fintype.card C - Fintype.card R < (s : ℤ) * T.centredParam l r)
    (c : C) (hc : T.varSign (r, c) = -s) : _root_.MvPolynomial.pderiv (T.varEquiv (r, c)) Q = 0 := by
  obtain ⟨h_weight, h_row⟩ := h_highest
  exact ((polarisation_eq_of_isCompactPrimitive hm.hasGap_row.injective h_row h_harm r s).2
    (h_weight r)
    (hm.sign_mul_relWeight_nonneg r s hr)).2 c hc

/-- Howe's argument: a column-stable subspace that contains a joint harmonic and the images (a)–(c)
below is the whole space.

Let `Φ` be a joint harmonic of the dual pair `T`, that is, a nonzero polynomial, highest of the
weights of the lowest `K`-types and harmonic for rows and columns. Let `G` be a space of polynomials
that is stable under the action `T.swap.oscRows` on the columns and contains `Φ`. Write `ρ` for the
action `T.oscRows` on the rows and `Λ` for `l.lowestKType`. Suppose that `G` contains
(a) `ρ X P` for every matrix `X` and every highest vector `P` of a weight `ν` with `ν - Λ` outside
`l.rootCone`, the cone of the positive roots,
(b) the images of the `E b a` with `ε a = ε b` and `l b < l a`,
(c) the images of the `E a a - Λ a`.
Then `G` is the whole space. -/
theorem New.IsJointHarmonic.howe_argument [DecidableEq C] [DecidableEq R] {Φ : MvPolynomial ι ℂ}
    (hΦ : IsJointHarmonic T l l' Φ) (G : Submodule ℂ (MvPolynomial ι ℂ))
    (hG_cols : ∀ Y : Matrix C C ℂ, G ∈ (T.swap.oscRows Y).invtSubmodule) (hΦ_mem : Φ ∈ G)
    (h_off_cone : ∀ (ν : R → ℤ) (P : MvPolynomial ι ℂ), l.IsKHighest T.oscRows ν P →
      ν - l.lowestKType ∉ l.rootCone → ∀ X : Matrix R R ℂ, T.oscRows X P ∈ G)
    (h_lower : ∀ a b : R, ε a = ε b → l b < l a →
      ∀ P : MvPolynomial ι ℂ, T.oscRows.E b a P ∈ G)
    (h_diag : ∀ (a : R) (P : MvPolynomial ι ℂ),
      T.oscRows.E a a P - (l.lowestKType a : ℂ) • P ∈ G) :
    G = ⊤ := by
  -- Induct on the degree. If `G` missed a polynomial of degree at most `j`, the orthogonal
  -- complement `perpInDegree j G` would contain a vector `Q ≠ 0` highest for the columns; it has
  -- all the properties that characterize the joint harmonic `Φ ∈ G` up to a scalar, so `Q ∈ G`
  -- and `Q = 0`.
  suffices h_deg : ∀ j : ℤ, polyDegreeLE j ≤ G by
    exact eq_top_iff'.2 fun P ↦ h_deg P.totalDegree fun d hd ↦ ofNat_le.2 (le_totalDegree hd)
  refine Int.strongRec (m := 0) (fun j hj_neg ↦ ?_) fun j _ ih ↦ ?_
  · have h_empty : {d : ι →₀ ℕ | (d.degree : ℤ) ≤ j} = ∅ := by ext; simp; lia
    simp [polyDegreeLE, restrictSupport_eq_span, h_empty]
  by_contra hj
  obtain ⟨-, Q, hQ, hQ_ne, -, h_col⟩ := l'.exists_highest_vector (ρ := T.swap.oscRows)
    (perpInDegree j G) (perpInDegree_ne_bot hj) fun _ _ hcd ↦ mapsTo_perpInDegree hcd (hG_cols _)
  -- `Q` is highest of weight `Λ` for the rows: take adjoints in `h_diag` and `h_lower`. If
  -- `E b a` maps `N` into `G`, then `E a b` maps the complement of `G` into that of `N`
  -- (`mapsTo_perpInDegree`).
  have h_weight (a : R) : T.oscRows.E a a Q = (l.lowestKType a : ℂ) • Q := by
    have h_stable : G ≤ G.comap (T.oscRows.E a a) :=
      fun P hP ↦ (G.sub_mem_iff_left (G.smul_mem _ hP)).1 (h_diag a P)
    exact sub_eq_zero.1 (eq_zero_of_mem_perpInDegree
      (sub_mem (mapsTo_perpInDegree rfl h_stable hQ) (smul_mem _ _ hQ)) (h_diag a Q))
  have h_row : T.oscRows.IsCompactPrimitive l Q := fun a b hab hl ↦
    eq_zero_of_mem_perpInDegree
      (mapsTo_perpInDegree hab (fun P _ ↦ h_lower a b hab hl P) hQ) mem_top
  have h_highest : l.IsKHighest T.oscRows l.lowestKType Q := ⟨h_weight, h_row⟩
  -- The Laplacians of the columns kill `Q` by Fischer's decomposition, as `G` is stable under the
  -- columns.
  have h_harm_col : T.swap.IsLaplaceHarmonic Q :=
    fun _ _ hcd ↦ fockLaplacian_eq_zero ih hQ hcd rfl fun h_mem ↦ hG_cols _ h_mem
  -- The Laplacians of the rows kill `Q`: it suffices to treat one whose value is a highest vector,
  -- of weight `Λ + e_a - e_b`.
  have h_harm_row : T.IsLaplaceHarmonic Q := by
    refine isLaplaceHarmonic_of_isKHighest h_highest fun a b hab h_highest' ↦ ?_
    by_cases h_cone :
        l.lowestKType + Pi.single a 1 - Pi.single b 1 - l.lowestKType ∈ l.rootCone
    · -- In the cone `l b ≤ l a` (pair with `-l`), so row `b` or row `a` of `Q` has variables of
      -- one sign only.
      have h_le : l b ≤ l a := by simpa [add_assoc] using h_cone (-l) (by simp)
      refine fockLaplacian_eq_zero_of_pderiv_eq_zero hab ?_
      have h_pure := hΦ.pderiv_eq_zero_of_lt_centredParam h_highest h_harm_col
      rcases hΦ.centredParam_lt_or_lt h_le with h_small | h_large
      · exact .inl fun c hc ↦ h_pure b (-1) (by simpa using h_small) c (by simpa using hc)
      · exact .inr (h_pure a 1 (by simpa using h_large))
    · -- Off the cone `h_off_cone` lets Fischer's decomposition apply again.
      exact fockLaplacian_eq_zero ih hQ hab rfl fun _ ↦ h_off_cone _ _ h_highest' h_cone _
  -- By uniqueness `Q = c • Φ`, so `Q ∈ G`.
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, Q = c • Φ := hΦ.unique
    ⟨hQ_ne, h_col, h_harm_row, h_highest, h_harm_col⟩ hΦ.isJointHighest.isPreJointHarmonic
  exact hQ_ne (eq_zero_of_mem_perpInDegree hQ (G.smul_mem c hΦ_mem))

end HoweArgument

/-!
## The projected joint harmonic and the local theta correspondence

The analytic part of the local theta correspondence. Let `π`, `π'` be an oscillator pair on Fock
space (`New.OscillatorPair`), `Φ` a joint harmonic of parameters `l`, `l'`
(`New.IsJointHarmonic`), and `Φ₁ = π(e_λ) Φ`, where `π(f) = ∫ f g • π g` is
`New.integratedRep π f`, `e_λ` is `New.HCParam.dsKernel l` (the signs come from the type of `l`),
and a polynomial is read as a vector of Fock space by `New.Fock.polyVector`.

The results are stated for the projection `π(e_λ)` of the first group, which acts on the rows; those
for the second group follow by `New.OscillatorPair.swap`. To work with `-λ` in place of `λ`, apply
them to the parameters `-l` and `-l'`; the kernel `e_{-λ}` is the conjugate of `e_λ`.
-/

namespace New.OscillatorPair

variable {R C I : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype I]
  [DecidableEq I] {η : I → ℤˣ} {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'}
  {Φ : MvPolynomial I ℂ} {T : FockDualPair (R := R) (C := C) ε ε' I}
  {π : USign ε →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}
  {π' : USign ε' →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}

open _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator

/-- Let `T` be the data of a dual pair in Fock space: a sign `T.globalSign`, integers `T.rowShift`
and `T.columnShift`, and variables indexed by `R × C`, with `R` and `C` nonempty. If `π` of `U(ε)`
and `π'` of `U(ε')` form an oscillator pair for `T` (two commuting oscillator representations on
one Fock space, `π` on the rows and `π'` on the columns), then `π'` and `π` form an oscillator pair
for `T.swap`. `T.swap` exchanges rows and columns, has sign `-T.globalSign`, row shift
`T.columnShift` and column shift `T.rowShift`. -/
theorem swap (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C] :
    OscillatorPair T.swap π' π where
  toOscillatorRep := hp.column_rep
  column_rep := by
    rw [T.swap_swap]
    exact hp.toOscillatorRep
  commute g h := (hp.commute h g).symm

end New.OscillatorPair
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientInclusion
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings inside the ring of all integral elements

Elementary facts on the inclusion of a coefficient ring into `ℤ̄_ℓ`, and a divisibility statement
for geometric sums in a ring with a divisibility-reflecting map to `ℤ̄_ℓ`.

* `New.CoeffRing.toIntQpBar`: the inclusion, which reflects divisibility
  (`New.CoeffRing.dvd_of_toIntQpBar_dvd`).
* `New.Selmer.pow_dvd_geom_sum`: for `α` near `1`, a high power of `ℓ` divides `∑ i < ℓ ^ N, α ^ i`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`;
  `New.CoeffRing.normLength` rescales `ℕ∞`-valued lengths over such a ring, a uniformiser `ϖ` having
  length `v(ϖ)`, so that lengths over different rings are comparable.
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements; throughout, the instance `ThePrime ℓ` fixes `ℓ` as the
  prime in play.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.IsDiscreteValuationRing

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-- The inclusion of a coefficient ring `O` (the ring of integers of a finite Galois extension of
`ℚ_ℓ` inside `ℚ̄_ℓ`) into the ring `ℤ̄_ℓ` of all integral elements. -/
def CoeffRing.toIntQpBar (O : CoeffRing ℓ) : O.val →+* intQpBar ℓ :=
  (Subalgebra.val O.val).toRingHom.codRestrict (intQpBar ℓ)
    fun x : O.val ↦ CoeffRing.norm_le_one x

@[simp] lemma CoeffRing.coe_toIntQpBar {O : CoeffRing ℓ} (x : O.val) :
    (O.toIntQpBar x).val = x.val := rfl

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Divisibility.NormalForm
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Couplings and the normal form

* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the couplings `Γ_e` and the normal form
  `F(ϖ z) = W exp (c_ϖ Ξ)` with `W` integral, `c_ϖ = ϖ ^ (p + 1) / p` and
  `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, for any rule that assigns partners to places.
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral; so its existence depends only on the valuation of `ϖ`
  (`New.HasNormalForm.exists_of_norm_eq`).
* `New.HasNormalForm.norm_coeff_subst_le_one`: if `F` has the normal form and `Z` is integral
  without constant term, then `F(ϖ Z)` is integral in degrees at most `B` if the couplings `Γ_e(Z)`
  with `e ∈ S`, `e ≤ log_p B` are divisible by some `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`.
* `New.HasNormalForm.of_dvd_sub`: it is enough to know the exponent modulo such a `π`.
* `New.dvd_pderiv_couplingSum_sub`: the derivatives of `Ξ` modulo `p`, if `0 ∉ S`. They are not
  needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology _root_.IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

/-- A substitution `Z` that is allowed (`HasSubst Z`) commutes with the exponential:
`(exp g)(Z) = exp (g(Z))` if `g(0) = 0`. -/
lemma subst_expSubst {σ τ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    {Z : σ → MvPowerSeries τ ℂ_[p]} (hZ : HasSubst Z) :
    (expSubst g).subst Z = expSubst (g.subst Z) :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const hZ _

end New
end GRHReadable
end


