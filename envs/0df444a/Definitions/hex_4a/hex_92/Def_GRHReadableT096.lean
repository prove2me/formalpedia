-- Prove2me | Definitions.hex_4a.hex_92.Def_GRHReadableT096
-- name    : GRHReadableT096
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:30:23.285671+00:00
-- url     : https://prove2.me/theorems/4a92e9cd-545c-5682-9fc6-22d922b7bc59
-- title:
--   Definitions bundle GRHReadableT096 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 74 declarations of that development: 9 definitions, 1 inductive type or structure, 1 instance and 63 theorems. The definitions and types are `GRHReadable.New.Floors.IsCutBessel`, `GRHReadable.New.Floors.IsCutBessel.formConst`, `GRHReadable.New.Floors.PlaceData.floorForm`, `GRHReadable.New.Floors.PlaceData.formIntegrand`, `GRHReadable.New.Floors.PlaceData.formMajorant`, `GRHReadable.New.Floors.RealPlaceSizes.gauge`, `GRHReadable.New.Floors.RealPlaceSizes.haarRatio`, `GRHReadable.New.Floors.lengthAt`, `GRHReadable.New.Floors.normalizedCellIntegral`, `GRHReadable.New.Orbital.oppositePairs`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.WeylCharacterFormula`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `New.Appendix.DiscreteSeries.GaussianShape`, `New.Appendix.DiscreteSeries.Localization`, `New.Spanning.Frames.Correlations`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Levels`, `New.Spanning.Frames.OneFrame`, `New.Spanning.Frames.QuadricPlancherel`, `New.Spanning.Frames.RealBandLimits`, `New.Spanning.Frames.RealPlaceGauge`, `New.Spanning.Frames.RealShells`.
--
--   **Imports.** It imports the bundles `GRHReadableT076`, `GRHReadableT080`, `GRHReadableT081` and `GRHReadableT082` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT111`, `GRHReadableT112` and `GRHReadableT113`; the statements `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity` and `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_f6.hex_7f.Def_GRHReadableT080
import Definitions.hex_9f.hex_cc.Def_GRHReadableT081
import Definitions.hex_4b.hex_42.Def_GRHReadableT082

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.WeylCharacterFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laurent polynomials on the torus and Weyl's character and dimension formulas

Let `ε : n → ℤˣ` be a family of signs and `K = New.maxCompactU ε` the group of unitary matrices in
the unitary group of `New.signMatrix ε`. Its Weyl group consists of the permutations `w` with
`ε ∘ w = ε`. Laurent polynomials are the elements of `ℂ[n → ℤ]`; they are evaluated on the diagonal
torus by `New.Orbital.torusEval`.

## Main definitions and results

* `New.HCParam.rootProd l r`: the product `∏ (x_a - x_b)` over the pairs with `r (ε a) (ε b)` and
  `l b < l a`, where `r` is `Eq` for the compact roots and `Ne` for the noncompact roots.
  `New.Orbital.rootProd_mem_leadingMonomials` finds its top monomial, whose exponent
  `New.HCParam.lowerCount l r a` counts such `b`.
* `New.Orbital.alternant`, `New.Orbital.IsWeylAntisymm`: the alternants `∑ sgn(w) x ^ (μ ∘ w)` over
  the Weyl group, and functions of the exponent that are antisymmetric.
* `New.HCParam.kTypeChar`: the average over conjugation of the matrix coefficient
  `New.weightMinors ν` (a product of principal minors), divided by `New.HCParam.kTypeNormSq ν`.
* `New.Orbital.weyl_character_kTypeChar`, `New.Orbital.weyl_denominator`: Weyl's character and
  denominator formulas for `K`. The first joins
  `New.Orbital.exists_kTypeChar_diagTorusK_eq_torusEval` (the character is a Laurent polynomial) and
  `New.Orbital.torusEval_rootProd_mul_kTypeChar_eq_alternant` (the formula).
* `New.weyl_dimension_formula`: Weyl's dimension formula for `U(n)`.
* `New.Variety.trace_weylRep`: Weyl's character formula at a tuple `g` of invertible matrices with
  distinct eigenvalues, reduced to the diagonal case `New.weyl_character` by conjugation.

Notions from other files:
* `New.HCParam ε`: integer vectors `n → ℤ`, used as weights and as doubled parameters `l = 2λ`.
* `New.HCParam.lowestKType`: the integer vector `Λ = λ + ρ - 2ρ_c` for a parameter `l = 2λ`, the
  highest weight of the lowest `K`-type. With all signs `1` one has `ρ_c = ρ`.
* `New.weylRep κ e`: the representation of `∏_τ GL(n_τ)` sending `g` to `∏_τ det(g_τ) ^ e_τ` times
  the Schur matrix `New.schur κ g`.

## Relation to the literature

Known result: Weyl character formula for U(n) and products of unitary groups. Here the formula for
`K` is deduced from the one for Schur modules at diagonal matrices (`New.weyl_character`): by
Schur's lemma, normalised means over conjugation of products of principal minors are traces of
twisted Schur modules. The dimension formula is obtained by a limit at 1, and the formula for
`∏_τ GL_a(ℂ)` at elements with distinct eigenvalues by diagonalisation. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

See also `Lib.DiscreteSeries.Character.FormalDegree`.
-/

noncomputable section

namespace New.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`New.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`New.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.AddMonoidAlgebra _root_.UnitAddTorus _root_.AddCircle _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The finite set of pairs of indices `(a, b)` with `ε a = 1` and `ε b = -1`. -/
def oppositePairs (ε : n → ℤˣ) : Finset (n × n) :=
  univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

/-! ### Top monomials, alternants and class functions -/

/-! ### Antisymmetric functions and dominant weights -/

end LaurentAlternants

/-! ## Characters of K-types and Weyl's character formula for K -/

end New.Orbital

/-!
## Weyl's dimension formula for U(n)

`New.weyl_dimension_formula` evaluates `Λ.kTypeNormSq = ∫ |New.weightMinors Λ k|² dk` over `U(n)`
(all signs `1`). In the classical theory this is the reciprocal of the dimension of the
representation of highest weight `Λ = λ - ρ`, where `ρ` is half the sum of the positive roots.
-/

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `New.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `New.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

omit [Nonempty n] in
/-- For g in U(diag ε), A = g − 1 and real t, the matrix γ = 1 + t A u⁻¹ with u = 1 − ((t − 1)/2) A
satisfies γᴴ J γ = J, where J = diag ε and the inverse of a non-unit is 0. -/
theorem conjTranspose_mul_signMatrix_mul_curve (g : USign ε) (t : ℝ) :
    let A : Matrix n n ℂ := g.1.1 - 1
    let u : Matrix n n ℂ := 1 - ((t - 1) * 2⁻¹) • A
    (1 + t • A * u⁻¹ʳ)ᴴ * signMatrix ε * (1 + t • A * u⁻¹ʳ) = signMatrix ε := by
  -- As `γ * u = 1 + ((1 + t) / 2) • A`, one has
  -- `(γ * u)ᴴ J (γ * u) - uᴴ J u = t • (gᴴ J g - J) = 0`.
  intro A u
  by_cases hu : IsUnit u
  · have factor : 1 + t • A * u⁻¹ʳ = (u + t • A) * hu.unit⁻¹ := by
      simp [add_mul, ← inverse_unit, mul_inverse_cancel _ hu]
    rw [factor, gram_mul, gram_inv_of_gram_eq]
    simp [u, A, mem_U.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
    module
  · simp [inverse_non_unit _ hu]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.GaussianShape
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

open _root_.Matrix.Norms.Frobenius

/-- If the entries of `w` lie in `[a, b]`, the projections `coordProj (t ≤ w ·)` to the coordinates
`{i | t ≤ w i}`, `a < t ≤ b`, add up to `diag w - a`; this is the resulting identity for their
traces against `X`. -/
lemma sum_trace_coordProj_mul (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) (X : Matrix n n ℂ) :
    ∑ t ∈ Ioc a b, (coordProj (t ≤ w ·) * X).trace = (intDiagonal w * X).trace - a * X.trace := by
  have h_card (i : n) : (#{t ∈ Ioc a b | t ≤ w i} : ℤ) = w i - a := by
    rw [show {t ∈ Ioc a b | t ≤ w i} = Ioc a (w i) by grind, Int.card_Ioc,
      Int.toNat_of_nonneg (sub_nonneg.2 (hw i).1)]
  simp only [trace, diag_apply, coordProj, diagonal_mul, (Ioc a b).sum_comm, mul_sum,
    ← sum_sub_distrib, ← sub_mul]
  exact sum_congr rfl fun i _ ↦ by simp [sum_ite, ← Int.cast_sub, ← h_card]

/-- An element of `K = maxCompactU ε` is a unitary matrix. -/
lemma maxCompactU_conjTranspose_mul_self (k : maxCompactU ε) :
    (k : Matrix n n ℂ)ᴴ * (k : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (U_one_mem_unitaryGroup ⟨_, k.property⟩)

/-- The entries of `paramAddRho l - l.lowestKType = 2 ρ_c` (written `twoRho l (ε · = ε ·)`) are at
most `n` in modulus, so the traces of `Z` against the diagonal matrices of the two weights differ
by at most `n ^ 2 ‖Z‖` (Frobenius norm). -/
lemma norm_trace_paramAddRho_sub_trace_lowestKType_le (l : HCParam ε) (Z : Matrix n n ℂ) :
    ‖(intDiagonal (paramAddRho l) * Z).trace - (intDiagonal l.lowestKType * Z).trace‖ ≤
      card n ^ 2 * ‖Z‖ := by
  have h_rho (i : n) : ‖(twoRho l (ε · = ε ·) i : ℂ)‖ ≤ card n :=
    (norm_intCast _).trans_le (mod_cast abs_twoRho_le (ε · = ε ·) i l)
  calc _ = ‖∑ i : n, twoRho l (ε · = ε ·) i * Z i i‖ := by simp [trace, lowestKType, sub_mul]
    _ ≤ ∑ _i : n, card n * ‖Z‖ :=
        norm_sum_le_of_le _ fun i _ ↦ norm_mul_le_of_le (h_rho i) (norm_apply_le Z i i)
    _ = card n ^ 2 * ‖Z‖ := by simp [sq, mul_assoc]

/-- Let `y` be invertible. Flensted-Jensen's integral `l.flenstedJensen g y` at the identity matrix
`g = 1` is the mean over `k ∈ K = maxCompactU ε` of `|weightMinors μ k| ^ 2 / weightMinors
(-paramAddRho l) (kᴴ y k)`, divided by the mean `μ.kTypeNormSq` of `|weightMinors μ k| ^ 2`. Suppose
that the denominator of the integrand is `exp (q - θ - r k)` for all `k ∈ K`, with `q` real and `θ`,
`r k` complex. Then `l.flenstedJensen 1 y / exp θ` differs from `exp (-q)` by the mean over `K` of
`|weightMinors μ k| ^ 2 exp (-q) (exp (r k) - 1)`, divided by `μ.kTypeNormSq`. -/
lemma flenstedJensen_div_exp_sub {y : Matrix n n ℂ} {θ : ℂ} {r : maxCompactU ε → ℂ} (hy : y.det ≠ 0)
    (h_denom : ∀ k : maxCompactU ε,
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * y * k) = cexp (q - θ - r k)) :
    l.flenstedJensen 1 y / cexp θ - Real.exp (-q) =
      (∫ k : maxCompactU ε,
          (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
  let F (k : maxCompactU ε) : ℂ :=
    weightMinors l.lowestKType (1 * k) * conj (weightMinors l.lowestKType k) /
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * y * k)
  have h_def : l.flenstedJensen 1 y =
      (∫ k : maxCompactU ε, F k ∂haarK ε) / l.lowestKType.kTypeNormSq := rfl
  have hF : Integrable F (haarK ε) := integrable_of_compactSpace <| by
    fun_prop (disch := simp [h_denom, hy, GeneralLinearGroup.det_ne_zero])
  have h_point (k : maxCompactU ε) :
      (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) =
        F k / cexp θ - (‖weightMinors l.lowestKType k‖ ^ 2 : ℝ) * Real.exp (-q) := by
    simp only [F, h_denom, one_mul, mul_conj', exp_sub, ofReal_mul, ofReal_pow, ofReal_exp,
      ofReal_neg, exp_neg]
    field_simp
  have h_sq : Integrable (fun k : maxCompactU ε ↦
      ((‖weightMinors l.lowestKType k‖ ^ 2 : ℝ) * Real.exp (-q) : ℂ)) (haarK ε) :=
    integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  have h_int : ∫ k : maxCompactU ε,
      (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε =
        (∫ k : maxCompactU ε, F k ∂haarK ε) / cexp θ -
          l.lowestKType.kTypeNormSq * Real.exp (-q) := by
    simp only [h_point]
    rw [integral_sub (hF.div_const _) h_sq, integral_div, integral_mul_const,
      integral_complex_ofReal]
  rw [h_int, h_def, sub_div,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (kTypeNormSq_pos l.lowestKType).ne'), div_right_comm]

/-- Let `δ T ≤ 10 ^ (-12)`, `T ≥ 1`, `0 ≤ N ≤ T`, `0 ≤ m ≤ exp (-Q / 2)` and
`|r| ≤ 10 ^ 6 δ (q + Q + N)`, with `δ`, `q`, `Q` nonnegative. Then `m exp (-q) |exp r - 1|` is at
most `exp (-q) m / 10 + exp (-5100 T)`: either `r` is small, or `m exp (-q)` is. -/
lemma mul_norm_exp_sub_one_le {m Q N : ℝ} {r : ℂ} (hT : 1 ≤ T) (hδ_nonneg : 0 ≤ δ)
    (hδT : δ * T ≤ 1e-12) (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hN_nonneg : 0 ≤ N) (hN : N ≤ T)
    (hm_nonneg : 0 ≤ m) (hm : m ≤ Real.exp (-(Q / 2))) (hr : ‖r‖ ≤ 10 ^ 6 * δ * (q + Q + N)) :
    m * Real.exp (-q) * ‖cexp r - 1‖ ≤ Real.exp (-q) / 10 * m + Real.exp (-(5100 * T)) := by
  set s : ℝ := q + Q + N with hs
  rcases le_total s (50000 * T) with h_small | h_large
  · have hr_small : ‖r‖ ≤ 1 / 20 := by linarith [mul_le_mul_of_nonneg_left h_small hδ_nonneg]
    calc m * Real.exp (-q) * ‖cexp r - 1‖ ≤ m * Real.exp (-q) * (2 * (1 / 20)) := by
          grw [Complex.norm_exp_sub_one_le (hr_small.trans (by norm_num)), hr_small]
      _ ≤ _ := by linarith [Real.exp_nonneg (-(5100 * T))]
  · have hδ_le : δ ≤ 1e-12 := (le_mul_of_one_le_right hδ_nonneg hT).trans hδT
    have hr_quarter : ‖r‖ ≤ s / 4 := by
      linarith [mul_le_mul_of_nonneg_right hδ_le (show 0 ≤ s by positivity)]
    have h_exp : ‖cexp r - 1‖ ≤ Real.exp ‖r‖ - 1 := by
      simpa using r.norm_exp_sub_sum_le_exp_norm_sub_sum 1
    calc m * Real.exp (-q) * ‖cexp r - 1‖
        ≤ Real.exp (-(Q / 2)) * Real.exp (-q) * Real.exp (s / 4) := by
          grw [hm, h_exp, hr_quarter, sub_one_lt]
      _ ≤ Real.exp (-(5100 * T)) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith
      _ ≤ Real.exp (-q) / 10 * m + Real.exp (-(5100 * T)) := le_add_of_nonneg_left (by positivity)

end New.DiscreteSeries
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Localization
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- A positive semidefinite matrix `z` is at least as close to `1` as `z²`, in Frobenius norm. -/
lemma norm_sub_one_le_norm_mul_self_sub_one {z : Matrix X X ℂ} (hz : z.PosSemidef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  -- As `z² - 1 = (z + 1) (z - 1)` and `(z + 1)² - 1 = z² + 2 z ≥ 0`, the difference of the squares
  -- is the trace of a positive semidefinite matrix.
  have h_pos : ((z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1)).PosSemidef :=
    ((posSemidef_conjTranspose_mul_self z).add (hz.add hz)).conjTranspose_mul_mul_same _
  have h_diff : (z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1) =
      (z * z - 1)ᴴ * (z * z - 1) - (z - 1)ᴴ * (z - 1) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hz.isHermitian.eq]
    noncomm_ring
  have h_trace : (0 : ℂ) ≤ (‖z * z - 1‖ ^ 2 : ℝ) - (‖z - 1‖ ^ 2 : ℝ) := by
    rw [← trace_star_mul_self_eq_norm_sq, ← trace_star_mul_self_eq_norm_sq, ← trace_sub, ← h_diff]
    exact h_pos.trace_nonneg
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (real_le_real.1 (sub_nonneg.1 h_trace))

variable {e : X ⊕ Fin M ≃ n} {φ : S → ℂ}

/-! ### The phases at the logarithms -/

/-- For `‖A‖ ≤ 1 / 2` (Frobenius norm) and `0 ≤ r ≤ 1`, the geometric series of `(1 + r • A)⁻¹` may
be multiplied by `D` and `A` and traced term by term. -/
lemma hasSum_trace_geom {A : Matrix n n ℂ} (hA : ‖A‖ ≤ 2⁻¹) (D : Matrix n n ℂ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    HasSum (fun i : ℕ ↦ trace (D * ((-(r • A)) ^ i * A))) (trace (D * ((1 + r • A)⁻¹ * A))) := by
  have h_small : ‖-(r • A)‖ < 1 := by
    simpa using (norm_smul_le_of_le_one r hA hr).trans_lt two_inv_lt_one
  have h_geom : HasSum (fun i : ℕ ↦ D * ((-(r • A)) ^ i * A))
      (D * (Ring.inverse (1 - -(r • A)) * A)) :=
    ((hasSum_geom_series_inverse _ h_small).mul_right A).mul_left D
  simpa [← nonsing_inv_eq_ringInverse] using
    h_geom.mapL (traceLinearMap n ℂ ℂ).toContinuousLinearMap

/-! ### Left translation by `U(X)` -/

/-! ### Decay away from the maximal compact subgroup -/

/-- For nonnegative reals `μ i`, one has `1 + ∑ μ i ≤ ∏ (1 + μ i)`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (hμ : ∀ i : ι, 0 ≤ μ i) :
    1 + ∑ i ∈ s, μ i ≤ ∏ i ∈ s, (1 + μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    nlinarith [hμ a, s.sum_nonneg fun i _ ↦ hμ i]

/-- For a complex square matrix `A` with its Frobenius norm, `1 + ‖A‖² ≤ |det (1 + Aᴴ A)|`. -/
lemma one_add_norm_sq_le_norm_det_one_add (A : Matrix n n ℂ) :
    1 + ‖A‖ ^ 2 ≤ ‖(1 + Aᴴ * A).det‖ := by
  -- In terms of the eigenvalues `μ i ≥ 0` of `Aᴴ * A` this is `1 + ∑ μ i ≤ ∏ (1 + μ i)`.
  have hA : (Aᴴ * A).PosSemidef := A.posSemidef_conjTranspose_mul_self
  let μ : n → ℝ := hA.isHermitian.eigenvalues
  have hμ (i : n) : 0 ≤ μ i := hA.eigenvalues_nonneg i
  have h_sum : ‖A‖ ^ 2 = ∑ i : n, μ i := by
    rw [← ofReal_inj, ← trace_star_mul_self_eq_norm_sq, hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [μ]
  have h_prod : ‖(1 + Aᴴ * A).det‖ = ∏ i : n, (1 + μ i) :=
    calc ‖(1 + Aᴴ * A).det‖ = ‖(Aᴴ * A).charpoly.eval (-1)‖ := by
          rw [eval_charpoly, map_neg, map_one, ← neg_add', det_neg]
          simp
      _ = ∏ i : n, ‖(-1 : ℂ) - μ i‖ := by
          simp [μ, hA.isHermitian.charpoly_eq, Polynomial.eval_prod]
      _ = ∏ i : n, (1 + μ i) := prod_congr rfl fun i _ ↦ by
          rw [← neg_add', norm_neg, ← ofReal_one, ← ofReal_add,
            Complex.norm_of_nonneg (add_nonneg zero_le_one (hμ i))]
  simpa [h_sum, h_prod] using one_add_sum_le_prod_one_add Finset.univ hμ

end New.DiscreteSeries

end Localization

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For a floor `b : Fin 𝔰.n`, that is b ≤ ϱ, and s in G^(b) = `floorGroup b`, the map σ ↦ s σ⁻¹ f,
with f the frame vector of floor b, carries the floor measure `F.floorMeasure b` to the quadric
measure `F.floorQuadricMeasure b`. -/
lemma measurePreserving_mulVec_orbitPoint {s : T.G} {F : PlaceData ι T m} (b : Fin 𝔰.n)
    (hs : s ∈ floorGroup b) :
    MeasurePreserving (s *ᵥ orbitPoint b ·) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  -- `s` preserves `floorVolume b` and the form, hence the disintegration along the form.
  let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := s
  have h_incl : MeasurePreserving
      (fun v : {i : 𝔰.BesselIndex // b ≤ floorOf i} → A ↦ inclMatrix A Subtype.val *ᵥ v)
      volume (floorVolume b) :=
    (by fun_prop : Measurable _).measurePreserving volume
  -- extension by zero intertwines `M` with its block on the floors from `b` on
  have h_vol : MeasurePreserving (M *ᵥ ·) (floorVolume b) (floorVolume b) :=
    h_incl.of_semiconj (measurePreserving_floor_block_mulVec hs)
      (inclMatrix_mulVec_floor_block b.is_le hs) (by fun_prop)
  have h_form : Mᴴ * T.splitGram * M = T.splitGram := s.prop
  have h_inv : s⁻¹.val.val * M = 1 := s.val.inv_mul
  have h_image : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ (F.floorQuadricMeasure b β).map (M *ᵥ ·) :=
    (F.isDisintegration_floorVolume b rfl).map h_form h_inv
  have h_same : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ F.floorQuadricMeasure b β :=
    F.isDisintegration_floorVolume b h_vol.map_eq
  have h_quadric :
      MeasurePreserving (M *ᵥ ·) (F.floorQuadricMeasure b) (F.floorQuadricMeasure b) :=
    { measurable := h_vol.measurable, map_eq := h_image.unique h_same }
  exact h_quadric.comp (measurePreserving_orbitPoint b)

/-- Let S be a subgroup that contains G^(l) = `floorGroup l`, the isometries fixing the basis
vectors of floor below l, and let R^(l) = `partialUnitriangularGroup l` be the group of the
isometries unitriangular on the first l frame vectors. If f ≥ 0 is measurable and left invariant
under R^(l+1) ∩ S, its integral for the measure `F.floorMeasure l` on G^(l) does not change under
right translation by an element s of R^(l) ∩ S. -/
lemma lintegral_floorMeasure_mul_right {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}
    {F : PlaceData ι T m} (hS : floorGroup l ≤ S)
    (hf_inv : (partialUnitriangularGroup (l + 1) ⊓ S).FixesLeft f)
    (hs : s ∈ partialUnitriangularGroup l ⊓ S) (hf : Measurable f := by fun_prop) :
    ∫⁻ x : T.G, f (x * s) ∂F.floorMeasure l = ∫⁻ x : T.G, f x ∂F.floorMeasure l := by
  obtain ⟨hs_unitri, hsS⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ S := Subgroup.mem_inf.mp hs
  obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup l, ∃ ν ∈ unipotentBelow l, s = γ * ν :=
    exists_floorGroup_mul_unipotentBelow hs_unitri
  -- The factor ν drops out: x γ ν = ((x γ) ν (x γ)⁻¹) x γ, and f is invariant under the conjugate.
  have h_drop (x : T.G) (hx : x ∈ floorGroup l) : f (x * (γ * ν)) = f (x * γ) := by
    have h_unitri : x * γ * ν * (x * γ)⁻¹ ∈ partialUnitriangularGroup (l + 1) :=
      unipotentBelow_le_partialUnitriangularGroup (conj_mem_unipotentBelow (mul_mem hx hγ) hν)
    have h_mem : x * γ * ν * (x * γ)⁻¹ ∈ S := by
      rw [mul_assoc x γ]
      exact mul_mem (mul_mem (hS hx) hsS) (inv_mem (hS (mul_mem hx hγ)))
    calc f (x * (γ * ν)) = f (x * γ * ν * (x * γ)⁻¹ * (x * γ)) := by
          rw [inv_mul_cancel_right, mul_assoc]
      _ = f (x * γ) := hf_inv _ ⟨h_unitri, h_mem⟩ (x * γ)
  rw [lintegral_floorMeasure_congr rfl h_drop]
  obtain h | rfl | h := lt_trichotomy l 𝔰.n
  · -- On G^(l), `f = f₀ ∘ orbitPoint b`; the points of `x` and of `x γ` differ by the action of
    -- `γ⁻¹`, and both maps carry the floor measure to the same quadric measure.
    let b : Fin 𝔰.n := ⟨l, h⟩
    obtain ⟨f₀, hf₀, hf_eq⟩ : ∃ f₀ : (𝔰.BesselIndex → A) → ℝ≥0∞,
        Measurable f₀ ∧ ∀ x ∈ floorGroup l, f x = f₀ (orbitPoint b x) :=
      exists_factor_orbitPoint b hf fun t ⟨ht_unitri, ht⟩ ↦ hf_inv t ⟨ht_unitri, hS ht⟩
    calc ∫⁻ x : T.G, f (x * γ) ∂F.floorMeasure l
        = ∫⁻ x : T.G, f₀ ((γ⁻¹ : T.G) *ᵥ orbitPoint b x) ∂F.floorMeasure l := by
          refine lintegral_floorMeasure_congr rfl fun x hx ↦ ?_
          rw [hf_eq _ (mul_mem hx hγ), orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev,
            Subgroup.coe_mul, Units.val_mul]
      _ = ∫⁻ v : 𝔰.BesselIndex → A, f₀ v ∂F.floorQuadricMeasure b :=
          (measurePreserving_mulVec_orbitPoint b (inv_mem hγ)).lintegral_comp hf₀
      _ = ∫⁻ x : T.G, f₀ (orbitPoint b x) ∂F.floorMeasure l :=
          ((measurePreserving_orbitPoint b).lintegral_comp hf₀).symm
      _ = ∫⁻ x : T.G, f x ∂F.floorMeasure l := (lintegral_floorMeasure_congr rfl hf_eq).symm
  · -- on the last floor G^(l) is H, under which `F.measureH` is right invariant
    rw [floorMeasure_top, ← lintegral_mconv_dirac, F.measureH_mconv_dirac (by simpa using hγ)]
  · -- above the last floor the group G^(l) is trivial
    have hγ_one : γ = 1 := by simpa [floorGroup_eq_bot h] using hγ
    simp [hγ_one]

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. If l + i = ϱ + 2, the convolution
(η_{ϱ+1}∗θ_{ϱ+1}) ∗ ⋯ ∗ (η_l∗θ_l) of i factors is invariant under right translation by every s in
G^(l) = `floorGroup l`. -/
lemma partialGroupMeasure_mconv_dirac {s : T.G} {F : PlaceData ι T m} (h : l + i = 𝔰.ϱ + 2)
    (hs : s ∈ floorGroup l) :
    F.partialGroupMeasure l i ∗ₘ dirac s = F.partialGroupMeasure l i := by
  induction i generalizing l s with
  | zero =>
    have hl : 𝔰.ϱ + 2 ≤ l := by lia
    have hs_one : s = 1 := by simpa [floorGroup_eq_bot hl] using hs
    rw [hs_one, mconv_dirac_one]
  | succ i ih =>
    -- Write the measure as `ρ ∗ₘ F.floorMeasure l` and apply `lintegral_floorMeasure_mul_right` to
    -- the `ρ`-average of a test function.
    let ρ : Measure T.G := F.partialGroupMeasure (l + 1) i ∗ₘ heisenbergMeasure l
    have h_split : F.partialGroupMeasure l (i + 1) = ρ ∗ₘ F.floorMeasure l := by
      rw [partialGroupMeasure, descConv, mconv_assoc]
    -- An element `t` of `R^(l+1) ∩ G^(l)` is `u * n` with `u` in `G^(l+1)`, absorbed by induction,
    -- and `n` in the Heisenberg group of floor `l`, absorbed by `heisenbergMeasure l`.
    have hρ_right (t : T.G) (ht : t ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
        ρ ∗ₘ dirac t = ρ := by
      obtain ⟨u, hu, n, hn, rfl⟩ :
          ∃ u ∈ floorGroup (l + 1), ∃ n ∈ floorUnipotent l, t = u * n :=
        exists_floorGroup_mul_floorUnipotent ht
      obtain ⟨hn_right, -⟩ := heisenbergMeasure_mconv_dirac hn
      have hu_right : F.partialGroupMeasure (l + 1) i ∗ₘ dirac u = F.partialGroupMeasure (l + 1)
        i :=
        ih (by lia) hu
      calc ρ ∗ₘ dirac (u * n)
          = F.partialGroupMeasure (l + 1) i ∗ₘ (heisenbergMeasure l ∗ₘ dirac u) ∗ₘ dirac n := by
            simp only [ρ, ← dirac_mconv_dirac, mconv_assoc]
        _ = (F.partialGroupMeasure (l + 1) i ∗ₘ dirac u) ∗ₘ (heisenbergMeasure l ∗ₘ dirac n) := by
            simp only [← dirac_mconv_heisenbergMeasure_comm hu, mconv_assoc]
        _ = ρ := by rw [hu_right, hn_right]
    refine ext_of_lintegral _ fun f hf ↦ ?_
    let avg (y : T.G) : ℝ≥0∞ := ∫⁻ x : T.G, f (x * y) ∂ρ
    have h_inv : (partialUnitriangularGroup (l + 1) ⊓ floorGroup l).FixesLeft avg := by
      intro t ht g
      simp only [avg, ← lintegral_mconv_dirac, ← dirac_mconv_dirac, ← mconv_assoc, hρ_right t ht]
    calc ∫⁻ x : T.G, f x ∂(F.partialGroupMeasure l (i + 1) ∗ₘ dirac s)
        = ∫⁻ y : T.G, avg (y * s) ∂F.floorMeasure l := by
          rw [lintegral_mconv_dirac, h_split, lintegral_mconv_symm (by fun_prop)]
          simp only [avg, mul_assoc]
      _ = ∫⁻ y : T.G, avg y ∂F.floorMeasure l :=
          lintegral_floorMeasure_mul_right le_rfl h_inv
            ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hs, hs⟩
      _ = ∫⁻ x : T.G, f x ∂F.partialGroupMeasure l (i + 1) := by
        rw [h_split, lintegral_mconv_symm hf]

/-- The group measure, the convolution over all floors, is right invariant. -/
instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    -- G^(0) is the whole group
    have hg : g ∈ floorGroup 0 := by simp
    rw [← mconv_dirac, groupMeasure, partialGroupMeasure_mconv_dirac (zero_add (𝔰.ϱ + 2)) hg]

/-- The measure θ_l = `F.floorMeasure l` of every floor of the place datum `F` is non-zero. -/
lemma floorMeasure_ne_zero {F : PlaceData ι T m} (l : ℕ) : F.floorMeasure l ≠ 0 := by
  obtain hl | rfl | hl : l < 𝔰.n ∨ l = 𝔰.n ∨ 𝔰.n < l := lt_trichotomy l 𝔰.n
  · -- the measure maps onto a non-zero quadric measure
    have h_map : (F.floorMeasure l).map (orbitPoint ⟨l, hl⟩) = F.floorQuadricMeasure ⟨l, hl⟩ :=
      (measurePreserving_orbitPoint ⟨l, hl⟩).map_eq
    have h_quadric : F.floorQuadricMeasure ⟨l, hl⟩ ≠ 0 := by
      simp (disch := fun_prop) [NeZero.ne]
    intro h_zero
    rw [h_zero, Measure.map_zero] at h_map
    exact h_quadric h_map.symm
  · rw [floorMeasure_top]
    exact NeZero.ne F.measureH
  · have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac]
    exact dirac_ne_zero

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Correlations
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The scale, near points and partial correlations

The structure `New.Floors.Gauge` collects the few facts about a place that the estimates use. A
correlation is a kernel on pairs of points with a character law; integrating it over the floors from
`l` on gives the partial correlations. The letters G^(l), R^(l), U_(<l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`: a scale with its constant Λ =
  `Γ.loss`, and the close positions.
* `New.Floors.PlaceData.IsPairingKernel`, `New.Floors.PlaceData.partialCorrelation`: kernels and
  partial correlations.
* `New.Floors.PlaceData.weightedSquare`, `New.Floors.PlaceData.weightedSquareIntegral`: the second
  moments of one frame.
* `New.Floors.Gauge.isBalanced_of_isNear`: near points are balanced.

Notions from other files:
* `New.Floors.PlaceData`: the data of a place, among them the level M = `F.levelUnit`, the compact
  set K = `F.boxSet` of the unitary group G = `T.G`, and the set `F.positions` of the elements by
  which the second point of a pair differs from the first.
* `New.Floors.PlaceData.IsNear`: g is near at j if R^(j) g meets K, for R^(j) =
  `partialUnitriangularGroup j`.
* `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.quotientMeasureFrom`: the measure of
  floor l on G^(l) = `floorGroup l`, and the convolution of the measures of the floors from l on.
* `New.Floors.Size`: a filtration `ofSize i` of the numbers by size; a vector or a matrix has size i
  if all its entries have.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

namespace PlaceData

/-- Suppose that on each floor a < n the σ with σ g near at a + 1 (`IsNear`) have mass at most V for
`F.floorMeasure a`, whatever g is. Then for every c the g with g c near at ϱ + 2 have mass at most
V^(n-l) for the measure `F.quotientMeasureFrom l` of the floors from l on. Here n = `𝔰.n` = ϱ + 1,
and ϱ is the number of hyperbolic pairs of the shape `𝔰`. -/
lemma quotientMeasureFrom_isNear_le {V : ℝ≥0∞} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) (l : ℕ)
    (c : T.G) :
    F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by
  -- Induction on the number of floors: peel off the lowest floor `l`, which has mass `≤ V`.
  induction hi : 𝔰.n - l generalizing l c with
  | zero =>
    -- only `F.measureH` is left, where the mass is at most 1, or `F.quotientMeasureFrom l` is a
    -- unit mass
    obtain rfl | hl : l = 𝔰.ϱ + 1 ∨ 𝔰.ϱ + 2 - l = 0 := by lia
    · simp [descConv, IsNear, measureH_setOf_mul_mem_boxSet_le_one, -Subtype.exists]
    · simp [hl, descConv, indicator_apply_le']
  | succ i ih =>
    have hl : l < 𝔰.n := by lia
    have h_meas : MeasurableSet {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} :=
      measurable_mul_const c measurableSet_isNear
    let mass (σ : T.G) : ℝ≥0∞ :=
      F.quotientMeasureFrom (l + 1) {x : T.G | F.IsNear (𝔰.ϱ + 2) (x * (σ * c))}
    let N : Set T.G := {σ : T.G | F.IsNear (l + 1) (σ * c)}
    have h_floor : F.floorMeasure l N ≤ V := by simpa using hV ⟨l, hl⟩ c
    -- if `σ * c` is not near at `l + 1`, no point `x * σ * c` with `x` on the higher floors is near
    have h_support : support mass ⊆ N := by
      have h_ae : ∀ᵐ x : T.G ∂F.quotientMeasureFrom (l + 1), x ∈ floorGroup (l + 1) :=
        ae_descConv_mem ae_floorMeasure_mem
      refine support_subset_iff'.2 fun σ hσ ↦ measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h_ae] with x hx_floor hx
      exact hσ (IsNear.of_floorGroup_mul hx hx_floor)
    calc F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)}
      _ = ∫⁻ σ : T.G, mass σ ∂F.floorMeasure l := by
        rw [quotientMeasureFrom_eq_succ_mconv, mconv_apply_eq_lintegral h_meas]
        simp only [mass, mem_ofPred_eq, mul_assoc]
      _ = ∫⁻ σ : T.G in N, mass σ ∂F.floorMeasure l :=
        (setLIntegral_eq_of_support_subset h_support).symm
      _ ≤ ∫⁻ _ : T.G in N, V ^ i ∂F.floorMeasure l :=
        lintegral_mono fun σ ↦ ih (l + 1) (σ * c) (by lia)
      _ ≤ V ^ (i + 1) := by grw [setLIntegral_const, h_floor, pow_succ]

end PlaceData

end New.Floors

namespace New.Floors.PlaceData

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

/-! ### The averaged kernel -/

/-- For a pairing kernel `k`, the modulus of the correlation from floor `l` on is at most
`F.pivotL1Norm l k g y`, the integral over floor `l` of the modulus of the correlation from floor
`l + 1` on. -/
lemma enorm_partialCorrelation_le (hk : F.IsPairingKernel j k d) :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.pivotL1Norm l k g y := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  exact enorm_integral_le_lintegral_enorm _

/-- Let `k` satisfy `F.IsPairingKernel j k d` with `j ≤ l`. Then `F.partialCorrelation l k`, the
integral of k(x g, x y) in x for `F.quotientMeasureFrom l`, is unchanged when both arguments are
left translated by the same `s` in R^(l) ∩ G^(j). -/
lemma partialCorrelation_mul_left (hk : F.IsPairingKernel j k d) (hl : j ≤ l)
    (hs : s ∈ partialUnitriangularGroup l ⊓ floorGroup j) :
    F.partialCorrelation l k (s * g) (s * y) = F.partialCorrelation l k g y := by
  -- Descending induction on the floor `l`.
  induction h_floor : 𝔰.ϱ + 2 - l generalizing l s g y with
  | zero =>
    -- Here no averaging is left; `s` lies in `T.besselU = unipotentBelow 𝔰.n` and commutes with
    -- `d`, so the character in `hk.equivariance` is `1`.
    obtain ⟨hs_unitri, hs_floor⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ floorGroup j :=
      Subgroup.mem_inf.1 hs
    have hs_U : s ∈ T.besselU := partialUnitriangularGroup_add_two_eq_besselU.le
      (partialUnitriangularGroup_anti (by lia) hs_unitri)
    have hs_N : s ∈ unipotentBelow 𝔰.n := by rwa [unipotentBelow_eq_besselU 𝔰.ϱ.le_succ]
    have h_law : F.partialCorrelation (𝔰.n + 1) k (s * g) (s * y) = F.partialCorrelation (𝔰.n + 1) k
      g y := by
      simpa [hk.conj_eq_self s hs_floor] using hk.equivariance hs_N hs_N g y
    -- from floor `l` on, as from floor `𝔰.n + 1 = 𝔰.ϱ + 2` on, the measure is the unit mass at `1`
    simpa [partialCorrelation, descConv, h_floor] using h_law
  | succ i ih =>
    -- `F.partialCorrelation l` is the integral of `Φ`, which is invariant by induction, so by
    -- `lintegral_floorMeasure_mul_right` the translate of `Φ` by `s` has the law of `Φ`.
    let Φ (σ : T.G) : ℂ := F.partialCorrelation (l + 1) k (σ * g) (σ * y)
    have h_inv : ∀ u ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup j, ∀ σ : T.G,
      Φ (u * σ) = Φ σ := by
      intro u hu σ
      simp only [Φ, mul_assoc]
      exact ih (hl.trans l.le_succ) hu (by lia)
    have h_law : IdentDistrib (fun σ ↦ Φ (σ * s)) Φ (F.floorMeasure l) (F.floorMeasure l) := by
      refine ⟨by fun_prop, by fun_prop, ext_of_lintegral _ fun φ hφ ↦ ?_⟩
      rw [lintegral_map hφ (by fun_prop), lintegral_map hφ (by fun_prop)]
      exact lintegral_floorMeasure_mul_right (f := fun σ ↦ φ (Φ σ)) (floorGroup_anti hl)
        (fun u hu σ ↦ congrArg φ (h_inv u hu σ)) hs
    simpa [hk.partialCorrelation_eq_integral_floorMeasure (l := l), Φ, mul_assoc] using
      h_law.integral_eq

end IsPairingKernel

end New.Floors.PlaceData

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricPlancherel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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
# Plancherel's formula on quadrics

Cauchy–Schwarz in the fibres and Plancherel's formula in the orthonormal coordinates bound a Fourier
kernel between two quadrics. Along a Heisenberg group a partial correlation is a Fourier transform
in the next frame vector. The letters G^(l), R^(l), U_(<l), Y^(l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`: the kernel from the quadric of a floor to
  the same quadric or to the whole floor, by solving in two disjoint blocks.
* `New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`: the correlation along a
  Heisenberg group.
* `New.Floors.Gauge.parseval_heisenbergMeasure_le`: Parseval's inequality along a Heisenberg group.

Notions from other files:
* `F.partialCorrelation l k g y`: the correlation from floor l on, an integral of k(σ g, σ y).
* `F.IsPairingKernel l k d`: the rules obeyed by an orbital integral twisted by d.
* `orbitPoint b σ`: the vector σ⁻¹ f_b, for the b-th frame vector f_b; its law on floor b is
  `F.floorQuadricMeasure b`.
* `Γ.vecsOfSize i`, `Γ.HasMatrixSize i`: vectors and matrices all of whose entries have size i.
* `FourierSqNormLe`: a bound for the kernel ψ(ξ ⟨v, y⟩) on square norms.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Masses on the floors and Fourier kernels -/

/-- Let f be measurable and left invariant under R^(b+1) = `partialUnitriangularGroup (b + 1)`. For
each g ∈ K let f(σ g) be at most Ψ(σ⁻¹ f_b) for σ in `floorGroup b`, with f_b the b-th frame vector,
where σ⁻¹ f_b = `orbitPoint b σ` and the measurable function Ψ has integral at most C over the
vectors of size 7 of the quadric of floor b. Then for every g the integral of f(σ g) over the σ on
floor b with σ g near at b + 1 (that is, R^(b+1) σ g meets K) is at most C. -/
lemma floorMassLe_of_chart {f : T.G → ℝ≥0∞} {C : ℝ≥0∞}
    (hf_inv : (partialUnitriangularGroup (b + 1)).FixesLeft f)
    (h_chart : ∀ g ∈ F.boxSet, ∃ Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞,
      ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure b ≤ C ∧
      Measurable Ψ ∧
      ∀ σ ∈ floorGroup b, f (σ * g) ≤ Ψ (orbitPoint b σ))
    (hf : Measurable f := by fun_prop) :
    F.FloorMassLe b C f := by
  classical
  -- If some `σ * g` is near at `b + 1`, then `ξ * g` lies in K for some `ξ` in
  -- `partialUnitriangularGroup b`, and the integral does not change when `g` is replaced by
  -- `ξ * g`. The vectors `σ⁻¹ f_b` that count then have size `1 + 6`.
  intro g
  let Φ : T.G → ℝ≥0∞ := {z | F.IsNear (b + 1) z}.indicator f
  have hΦ : Measurable Φ := hf.indicator measurableSet_isNear
  refine (lintegral_indicator (measurable_mul_const g measurableSet_isNear) _).ge.trans ?_
  change ∫⁻ σ, Φ (σ * g) ∂F.floorMeasure b ≤ C
  obtain h_far | ⟨ξ, hξ, h_box⟩ := em' (F.IsNear b g)
  · have h_zero (σ : T.G) (hσ : σ ∈ floorGroup b) : Φ (σ * g) = 0 :=
      ite_eq_right fun h_near ↦ h_far (IsNear.of_floorGroup_mul h_near hσ le_self_add)
    grw [lintegral_le_of_ae_imp ae_floorMeasure_mem (g := 0) fun σ hσ ↦ (h_zero σ hσ).le]
    simp
  obtain ⟨Ψ, hΨ_int, hΨ_meas, hΨ_le⟩ : ∃ Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞,
      ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure b ≤ C ∧ Measurable Ψ ∧
      ∀ σ ∈ floorGroup b, f (σ * (ξ * g)) ≤ Ψ (orbitPoint b σ) :=
    h_chart (ξ * g) h_box
  have hΦ_inv : (partialUnitriangularGroup (b + 1) ⊓ ⊤).FixesLeft fun σ : T.G ↦ Φ (σ * g) := by
    simp +contextual [Φ, indicator, hf_inv, mul_assoc]
  have hΦ_le (σ : T.G) (hσ : σ ∈ floorGroup b) :
      Φ (σ * ξ * g) ≤ (Γ.vecsOfSize 7).indicator Ψ (orbitPoint b σ) := by
    rw [mul_assoc]
    refine indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
    have h_size : orbitPoint b σ ∈ Γ.vecsOfSize 7 :=
      orbitPoint_mem_vecsOfSize hσ (Γ.hasMatrixSize_boxSet h_box) h_near
    rw [indicator_of_mem h_size]
    exact hΨ_le σ hσ
  calc ∫⁻ σ, Φ (σ * g) ∂F.floorMeasure b
    _ = ∫⁻ σ, Φ (σ * ξ * g) ∂F.floorMeasure b :=
      (lintegral_floorMeasure_mul_right le_top hΦ_inv ⟨hξ, Subgroup.mem_top ξ⟩).symm
    _ ≤ ∫⁻ σ, (Γ.vecsOfSize 7).indicator Ψ (orbitPoint b σ) ∂F.floorMeasure b :=
      lintegral_le_of_ae_imp ae_floorMeasure_mem hΦ_le
    _ = ∫⁻ v, (Γ.vecsOfSize 7).indicator Ψ v ∂F.floorQuadricMeasure b :=
      (measurePreserving_orbitPoint b).lintegral_comp (hΨ_meas.indicator measurableSet_vecsOfSize)
    _ ≤ C := (lintegral_indicator_le Ψ (Γ.vecsOfSize 7)).trans hΨ_int

/-- For every g, the σ on floor b with σ g near at b + 1 (`F.IsNear`) have mass at most
Λ^(99 · 13 n) times the volume of the vectors of size 11 in X'. Here Λ = `Γ.loss` is the constant of
the gauge, n = `𝔰.n`, and X' is spanned by the orthonormal vectors indexed by `F.FreeIndex`. -/
lemma floorMassLe_one (b : Fin 𝔰.n) :
    F.FloorMassLe b
      (Γ.loss ^ (99 * 𝔰.n * (7 + 6)) * volume (Γ.ofSize 11) ^ Fintype.card F.FreeIndex) 1 := by
  refine Γ.floorMassLe_of_chart (by simp) fun _ _ ↦ ⟨1, ?_, measurable_one, by simp⟩
  have h_vol : ∫⁻ _ : F.FreeIndex → A in Γ.vecsOfSize (7 + 4), 1 ≤
      volume (Γ.ofSize 11) ^ Fintype.card F.FreeIndex :=
    (setLIntegral_one _).le.trans (volume_coordinateBox F.FreeIndex (Γ.ofSize 11)).le
  exact setLIntegral_orthonormalPart_le (φ := 1) (.inr rfl) h_vol measurable_one

/-- Plancherel's inequality for the amplitude of floor b, that is, the Fourier transform of a
correlation along the quadric of that floor. Let k be a pairing kernel for the element d at floor b,
let t lie in `floorGroup b`, let t⁻¹ q lie in `unipotentBelow b`, and let the matrix q x have
entries of size j (`Γ.HasMatrixSize j`). Let ρ be the Haar measure `floorVolume b` on the vectors of
floor at least b, or the measure `F.floorQuadricMeasure b` of the quadric of floor b. Integrate the
correlation from floor b + 1 on at (σ x, σ y) against ψ(ξ ⟨v + v₀, t σ⁻¹ f_b⟩) over σ on floor b.
Here ψ is the additive character of the place, ⟨·,·⟩ is the form with Gram matrix `T.splitGram`, and
σ⁻¹ f_b = `orbitPoint b σ`, with f = (e_0, …, e_{ϱ-1}, z) the frame. The integral for ρ of the
squared modulus of this transform over the v of size i (`Γ.vecsOfSize i`) is at most Λ^(99 n (i+6))
Λ^(99 n (j+12)) (c / |ξ|)^(card `F.FreeIndex`) times the squared L² norm of the correlation on floor
b. -/
lemma correlation_plancherel (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b) (ξ : Aˣ)
    (v₀ : 𝔰.BesselIndex → A) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize i,
        ‖∫ σ : T.G, ψ (ξ * star (v + v₀) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint b σ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b‖ₑ ^ 2 ∂ρ ≤
      Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 12)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b := by
  -- On `G^(b)` the correlation is a measurable function `f₀` of `σ⁻¹ f_b`, so a function `f` of
  -- `t σ⁻¹ f_b` that vanishes off size `j + 6`. The shift by `v₀` multiplies `f` by a phase.
  let κ (σ : T.G) : ℂ := F.partialCorrelation (b + 1) k (σ * x) (σ * y)
  have hκ_inv : (partialUnitriangularGroup (b + 1) ⊓ floorGroup b).FixesLeft κ := by
    simp +contextual [κ, hk.partialCorrelation_mul_left, mul_assoc]
  obtain ⟨f₀, hf₀_meas, hf₀⟩ : ∃ f₀ : (𝔰.BesselIndex → A) → ℂ, Measurable f₀ ∧
      ∀ σ ∈ floorGroup b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f₀ (orbitPoint b σ) :=
    exists_factor_orbitPoint b (Φ := κ) (by fun_prop) hκ_inv
  let f : (𝔰.BesselIndex → A) → ℂ := (Γ.vecsOfSize (j + 6)).indicator fun w ↦ f₀ (t⁻¹ *ᵥ w)
  let φ (w : 𝔰.BesselIndex → A) : ℂ := ψ (ξ * star v₀ ⬝ᵥ T.splitGram *ᵥ w) * f w
  have hf_meas : Measurable f := .indicator (by fun_prop) measurableSet_vecsOfSize
  have hφ_meas : Measurable φ := by
    unfold φ
    fun_prop
  have h_law : MeasurePreserving (fun σ ↦ t *ᵥ orbitPoint b σ) (F.floorMeasure b)
      (F.floorQuadricMeasure b) :=
    measurePreserving_mulVec_orbitPoint b ht
  have h_eq : ∀ᵐ σ ∂F.floorMeasure b,
      F.partialCorrelation (b + 1) k (σ * x) (σ * y) = f (t *ᵥ orbitPoint b σ) := by
    filter_upwards [Γ.correlation_support ht h_size hk y hq, ae_floorMeasure_mem] with σ h_supp hσ
    revert h_supp
    simp +contextual [f, indicator, not_imp_comm, hf₀ σ hσ]
  have hκ_int : Integrable κ (F.floorMeasure b) := hk.integrable_partialCorrelation_succ
  have hf_int : Integrable f (F.floorQuadricMeasure b) :=
    (h_law.integrable_comp hf_meas.aestronglyMeasurable).1 (hκ_int.congr h_eq)
  have hφ_int : Integrable φ (F.floorQuadricMeasure b) :=
    hf_int.bdd_mul (c := 1) (by fun_prop) (by simp)
  have hφ_supp (w : 𝔰.BesselIndex → A) (hw : φ w ≠ 0) : w ∈ Γ.vecsOfSize (j + 6) :=
    mem_of_indicator_ne_zero (right_ne_zero_of_mul hw)
  have h_fourier (v : 𝔰.BesselIndex → A) :
      ∫ σ, ψ (ξ * star (v + v₀) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint b σ) *
          F.partialCorrelation (b + 1) k (σ * x) (σ * y) ∂F.floorMeasure b =
        ∫ w, ψ (ξ * star v ⬝ᵥ T.splitGram *ᵥ w) * φ w ∂F.floorQuadricMeasure b := by
    rw [← h_law.map_eq, integral_map h_law.aemeasurable (by fun_prop)]
    exact integral_congr_ae (h_eq.mono fun σ hσ ↦ by
      simp [φ, hσ, mul_add, mul_assoc, AddChar.map_add_eq_mul])
  have h_norm : ∫⁻ σ, ‖F.partialCorrelation (b + 1) k (σ * x) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure b =
      ∫⁻ w, ‖φ w‖ₑ ^ 2 ∂F.floorQuadricMeasure b := by
    rw [← h_law.lintegral_comp (by fun_prop)]
    exact lintegral_congr_ae (h_eq.mono fun σ hσ ↦ by simp [φ, hσ, ← ofReal_norm])
  simp only [h_fourier, h_norm]
  exact Γ.fourierSqNormLe_floorQuadricMeasure ξ hρ φ hφ_meas hφ_int hφ_supp

/-! ### Correlations along a Heisenberg group -/

/-- Parseval's inequality along the Heisenberg group N = `floorUnipotent a` of floor a. Let k be a
pairing kernel from floor a + 1 on for the element d, and let the characters of the two points
differ by the invertible frequency ξ on N. For n ∈ N with Φ(n) ≠ 0, let n lie in S and let Φ(n) be
at most C times the squared correlation `F.partialCorrelation` from floor a + 1 on at (n^ε x, n y).
For each n₀ ∈ S let there be t in `partialUnitriangularGroup (a + 1) ⊓ floorGroup a` and q in
`unipotentBelow (a + 1)` such that t q x has entries of size i and, for each n ∈ S, v / u has size
j for some v congruent to (t n₀ (t n)⁻¹ - 1) e*_a modulo the e_b with b < a (`CongrBelow`). Then
the integral of Φ over N is at most C (c / |ξ u|)^(rank X') |u|^(ρ+1/2) Λ^(100 n (i+j+31)) times
the integral over σ on floor a + 1 of the squared correlation from floor a + 2 on at (σ x, σ y).
Here c = `P.kernelBound`, rank X' = `card F.FreeIndex`, |u|^(ρ+1/2) = `F.floorModulus a u` with ρ
the rank of the vector part of N, Λ = `Γ.loss` is the constant of the gauge, and the n in its
exponent is `𝔰.n`. -/
lemma parseval_heisenbergMeasure_le {S : Set T.G} {i : ℕ} {Φ : T.G → ℝ≥0∞} (ξ u : Aˣ) (ε : ℕ)
    (C : ℝ≥0∞) (hk : F.IsPairingKernel (a + 1) k d) (x y : T.G)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (hΦ : ∀ n ∈ floorUnipotent a, Φ n ≠ 0 →
      n ∈ S ∧ Φ n ≤ C * ‖F.partialCorrelation (a + 1) k (n ^ ε * x) (n * y)‖ₑ ^ 2)
    (h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
      ∃ q ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize i (t * q * x).val.val ∧
      ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        u⁻¹.val • v ∈ Γ.vecsOfSize j) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤
      C * ((P.kernelBound / P.modulus (ξ * u)) ^ Fintype.card F.FreeIndex * F.floorModulus a u *
        Γ.loss ^ (100 * 𝔰.n * (i + j + 31)) *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (a + 1)) := by
  -- Fix `n₀` in the support of `Φ`, write the element that `h_centre` gives as `t * r`, and
  -- substitute `n = r⁻¹ t⁻¹ n(v) t r n₀`. The correlation at `n` is a Fourier transform read at a
  -- translate of `v.1 / u`, and `h_close` bounds the size of a lift of `(n(v)⁻¹ - 1) e*_a / u`.
  obtain h_zero | h_int := eq_or_ne (∫⁻ n, Φ n ∂heisenbergMeasure a) 0
  · exact h_zero.trans_le zero_le
  obtain ⟨n₀, hn₀, hn₀_ne⟩ : ∃ n₀ ∈ floorUnipotent a, Φ n₀ ≠ 0 :=
    exists_ne_zero_of_ae ae_mem_floorUnipotent h_int
  obtain ⟨hn₀_mem, -⟩ := hΦ n₀ hn₀ hn₀_ne
  obtain ⟨t₀, ht₀, q, hq, h_size, h_close⟩ := h_centre n₀ hn₀_mem
  obtain ⟨t, ht, r, hr, rfl⟩ : ∃ t ∈ floorGroup (a + 1), ∃ r ∈ floorUnipotent a, t₀ = t * r :=
    exists_floorGroup_mul_floorUnipotent ht₀
  obtain ⟨w, rfl⟩ := exists_eq_heisenbergElem_of_mem hr
  obtain ⟨z, rfl⟩ := exists_eq_heisenbergElem_of_mem hn₀
  let N (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) : T.G :=
    (P.heisenbergElem a w)⁻¹ * (t⁻¹ * P.heisenbergElem a v * t) *
      (P.heisenbergElem a w * P.heisenbergElem a z)
  have hN (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      N v ∈ floorUnipotent a := by
    simp only [N, mul_heisenbergElem (inv_mem ht), inv_mul_cancel_right]
    exact mul_mem (mul_mem (inv_mem hr) (heisenbergElem_mem_floorUnipotent a _)) (mul_mem hr hn₀)
  -- the vector part of `N v` is `t⁻¹ v.1 + z.1`
  have h_fourier (v : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      F.partialCorrelation (a + 1) k (N v ^ ε * x) (N v * y) =
        ∫ σ, ψ ((-ξ * star u).val * star (u⁻¹.val • inclMatrix A Subtype.val *ᵥ v.1 +
            u⁻¹.val • t.val.val *ᵥ inclMatrix A Subtype.val *ᵥ z.1) ⬝ᵥ
              T.splitGram *ᵥ t *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
    simp only [N, mul_heisenbergElem (inv_mem ht), inv_mul_cancel_right, heisenbergElem_inv,
      heisenbergElem_mul, partialCorrelation_heisenbergElem_eq_integral a hk h_twist]
    congr 3 with σ
    simp only [← add_assoc, ← form_mulVec_mulVec t _ (orbitPoint _ _), mulVec_add,
      inclMatrix_mulVec_floor_block a.2, inv_mem, ht]
    simp [← inverse_star_unit, star_mulVec_dotProduct, mul_add, mul_assoc]
  -- the measure is invariant under the group on both sides and under conjugation by `t`
  have h_subst : ∫⁻ n, Φ n ∂heisenbergMeasure a =
      ∫⁻ n, Φ ((P.heisenbergElem a w)⁻¹ * (t⁻¹ * n * t) *
        (P.heisenbergElem a w * P.heisenbergElem a z)) ∂heisenbergMeasure a := by
    obtain ⟨-, h_left⟩ := heisenbergMeasure_mconv_dirac hr
    obtain ⟨h_right, -⟩ := heisenbergMeasure_mconv_dirac (mul_mem hr hn₀)
    rw [lintegral_eq_of_dirac_mconv_eq (h_left.trans h_right.symm),
      lintegral_eq_of_dirac_mconv_eq (dirac_mconv_heisenbergMeasure_comm ht)]
  have h_unip : t⁻¹ * (t * P.heisenbergElem a w * q) ∈ unipotentBelow (a + 1) := by
    simpa [mul_assoc] using mul_mem (Subgroup.mem_inf.1 hr).right hq
  rw [h_subst]
  -- Plancherel's bound on floor `a + 1`, at the frequency `-ξ * star u`
  refine lintegral_heisenbergMeasure_le (j := j) u
    (Γ.correlation_plancherel (b := a.succ) ht h_size hk y h_unip (-ξ * star u)
      (u⁻¹.val • t.val.val *ᵥ inclMatrix A Subtype.val *ᵥ z.1) (.inl rfl))
    fun v h_ne ↦ ?_
  obtain ⟨h_mem, h_le⟩ :
      N v ∈ S ∧ Φ (N v) ≤ C * ‖F.partialCorrelation (a + 1) k (N v ^ ε * x) (N v * y)‖ₑ ^ 2 :=
    hΦ (N v) (hN v) h_ne
  have h_inv : t * P.heisenbergElem a w * P.heisenbergElem a z *
      (t * P.heisenbergElem a w * N v)⁻¹ = (P.heisenbergElem a v)⁻¹ := by
    simp only [N]
    group
  rw [h_fourier v] at h_le
  refine ⟨?_, h_le⟩
  rw [← h_inv]
  exact h_close (N v) h_mem

end New.Floors.Gauge
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- At the position x and the point g, the double integral ∬ ω(στ⁻¹) k(σg, σgx)
conj(k'(τw_p⁻¹g, τw_p⁻¹gx)) dθ_j(τ) dθ_j(σ). Here θ_j = `F.floorMeasure j`, w_p = `weylElem j p`,
and k, k' are the correlations from floor j + 1 on of
`New.Floors.PlaceData.partialCorrelationProduct` for the twist `weylRatio j p q`. -/
def PlaceData.formIntegrand (ω : T.G → ℂ) (g : T.G) : ℂ :=
  ∫ σ : T.G, ∫ τ : T.G, ω (σ * τ⁻¹) *
    F.partialCorrelationProduct (j + 1) W x (weylRatio j p q) (σ * weylElem j p * τ⁻¹)
      (σ * g) ∂F.floorMeasure j ∂F.floorMeasure j

/-- The form 𝓘_j(p, q; ω): the density κ_j = `F.headDensity j p q` times the integral of the double
integral `New.Floors.PlaceData.formIntegrand` over the position against 𝖬 = `F.groupMeasure` and
over the point against 𝗆_j = `F.partialGroupMeasure 0 j`. -/
def PlaceData.floorForm (ω : T.G → ℂ) : ℂ :=
  (F.headDensity j p q).toReal *
    ∫ z : T.G × T.G, F.formIntegrand j p q W z.1 ω z.2 ∂F.groupMeasure.prod
      (F.partialGroupMeasure 0 j)

/-- The majorant of the form at the position `x`: the integral against
𝗆_j = `F.partialGroupMeasure 0 j` of the product of two factors `F.pivotL1Norm j`, one for each
kernel, each the integral over floor j of the modulus of the partial correlation from floor j + 1
on. -/
def PlaceData.formMajorant : ℝ≥0∞ :=
  ∫⁻ g : T.G, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
      ((weylElem j p)⁻¹ * g * x) ∂F.partialGroupMeasure 0 j

end

variable {j p q W x}

/-- The inner product of two orbital integrals as an integral over two copies of the group. Let Γ be
a gauge for the place datum F and μ a Haar measure. Let W be a continuous cut Bessel function, that
is a Bessel function that vanishes off the 𝖴-translates of the box of F. Let p and q be heads of
length ϱ for Γ, with Weyl elements w_p = `weylElem 𝔰.ϱ p` and w_q, and let x be in the subgroup
G^(ϱ) = `floorGroup 𝔰.ϱ`. Write J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dμ(y) for `besselOrbitalIntegral μ W γ`.
Then ⟨J(w_p x), J(w_q x)⟩ is the μ×μ-integral over (y, y') of ⟨Wy, Wy'⟩ times the conjugate of
⟨W((w_p x)⁻¹y), W((w_q x)⁻¹y')⟩. -/
theorem Gauge.inner_besselOrbitalIntegral {p q : ℕ → Aˣ} {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (Γ : Gauge F) (hk : F.IsCut W) {μ : Measure T.G} [IsHaarMeasure μ] (hW : Continuous W)
    (hp : Γ.IsHead 𝔰.ϱ p) (hq : Γ.IsHead 𝔰.ϱ q) (hx_top : x ∈ floorGroup 𝔰.ϱ) :
    ⟪besselOrbitalIntegral μ W (weylElem 𝔰.ϱ p * x),
      besselOrbitalIntegral μ W (weylElem 𝔰.ϱ q * x)⟫_ℂ =
      ∫ z : T.G × T.G, ⟪W z.1, W z.2⟫_ℂ *
        conj ⟪W ((weylElem 𝔰.ϱ p * x)⁻¹ * z.1), W ((weylElem 𝔰.ϱ q * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
  -- The coordinate `i` of `besselOrbitalIntegral μ W (weylElem 𝔰.ϱ r * x)` is the integral of
  -- `f r i`.
  let f (r : ℕ → Aˣ) (i : I × I) (y : T.G) : ℂ :=
    W y i.1 * conj (W ((weylElem 𝔰.ϱ r * x)⁻¹ * y) i.2)
  -- For a head `r`, `f r i` is continuous by `hW` and lives on the compact set of points of size
  -- 60 n².
  have h_integrable {r : ℕ → Aˣ} (hr : Γ.IsHead 𝔰.ϱ r) (i : I × I) : Integrable (f r i) μ := by
    have h_support : HasCompactSupport (f r i) := by
      refine .intro (Γ.isCompact_hasMatrixSize (j := 60 * 𝔰.n ^ 2)) fun y hy ↦ ?_
      by_contra h_ne
      obtain ⟨h_left, h_right⟩ :
          W y i.1 ≠ 0 ∧ conj (W ((weylElem 𝔰.ϱ r * x)⁻¹ * y) i.2) ≠ 0 := mul_ne_zero_iff.1 h_ne
      refine hy (Γ.hasMatrixSize_of_ne_zero hk hr hx_top (fun h_zero ↦ ?_) fun h_zero ↦ ?_)
      · exact h_left (by rw [h_zero, PiLp.zero_apply])
      · exact h_right (by rw [h_zero, PiLp.zero_apply, map_zero])
    exact h_support.integrable
  have h_integrable_prod (i : I × I) :
      Integrable (fun z : T.G × T.G ↦ conj (f p i z.1) * f q i z.2) (μ.prod μ) :=
    (Complex.conjCLE.integrable_comp_iff.2 (h_integrable hp i)).mul_prod (h_integrable hq i)
  calc ⟪besselOrbitalIntegral μ W (weylElem 𝔰.ϱ p * x),
         besselOrbitalIntegral μ W (weylElem 𝔰.ϱ q * x)⟫_ℂ
    _ = ∑ i : I × I, conj (∫ y : T.G, f p i y ∂μ) * ∫ y : T.G, f q i y ∂μ := by
      simp only [PiLp.inner_apply, inner_apply', besselOrbitalIntegral, f]
    _ = ∑ i : I × I, ∫ z : T.G × T.G, conj (f p i z.1) * f q i z.2 ∂μ.prod μ := by
      simp only [← integral_conj, ← integral_prod_mul]
    _ = ∫ z : T.G × T.G, ∑ i : I × I, conj (f p i z.1) * f q i z.2 ∂μ.prod μ :=
      (integral_finsetSum _ fun i _ ↦ h_integrable_prod i).symm
    _ = ∫ z : T.G × T.G, ⟪W z.1, W z.2⟫_ℂ * conj ⟪W ((weylElem 𝔰.ϱ p * x)⁻¹ * z.1),
        W ((weylElem 𝔰.ϱ q * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
      refine integral_congr_ae (.of_forall fun z : T.G × T.G ↦ ?_)
      simp only [f, PiLp.inner_apply, inner_apply', sum_prod_type, Finset.sum_mul_sum,
        _root_.map_sum, map_mul, conj_conj]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ by ring

/-- Let `W` be a cut Bessel function for the place datum `F`, which has a gauge, and `p`, `q` two
sequences of units. The kernel `⟪W g, W (w y)⟫`, with `w` = `weylRatio j p q`, satisfies the rules
of `New.Floors.PlaceData.IsPairingKernel`: it is measurable, transforms by a character under the
unipotent groups, its `w` commutes with the group of floor `j`, it has bounded mass, and its partial
correlations vanish unless the first point is near. -/
lemma Gauge.isPairingKernel_frameCorrelation (Γ : Gauge F) (hW : F.IsCut W) (j : ℕ) (p q : ℕ → Aˣ) :
    F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) := by
  have hW_meas : StronglyMeasurable W := hW.stronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : T.G, ‖W y‖ ≤ C := hW.bounded
  refine
    { measurable := by fun_prop
      equivariance := fun {l u v} hu hv g y ↦ ?_
      conj_eq_self := fun σ hσ ↦ ?_
      exists_lintegral_le := fun l ↦ ?_
      isNear_of_partialCorrelation_ne_zero := fun {l g y} h_ne ↦ ?_ }
  · -- The law holds under the integral. Move `u` and `v` to the left by conjugation; they stay in
    -- the Bessel group `besselU`, where `W` transforms by the character
    -- `ψ (simpleRootSum · / F.levelUnit)`.
    simp only [partialCorrelation, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have hσ' : σ ∈ floorGroup l := floorGroup_anti l.le_succ hσ
    have h_left : W (σ * (u * g)) = ψ (F.levelUnit⁻¹.val * simpleRootSum (σ * u * σ⁻¹)) • W
      (σ * g) := by
      rw [show σ * (u * g) = σ * u * σ⁻¹ * (σ * g) by group]
      exact hW.map_unipotent_mul _ (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hu))
        (σ * g)
    let v' : T.G := (weylRatio j q p)⁻¹ * (σ * v * σ⁻¹) * weylRatio j q p
    have hv' : v' ∈ T.besselU :=
      conj_mem_unitriangular (by simp [coe_weylRatio, blockTriangular_diagonal])
        (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hv))
    have h_right : W (weylRatio j p q * (σ * (v * y))) =
        ψ (F.levelUnit⁻¹.val * simpleRootSum v') • W (weylRatio j p q * (σ * y)) := by
      have h_point : weylRatio j p q * (σ * (v * y)) = v' * (weylRatio j p q * (σ * y)) := by
        simp [v', weylRatio, mul_assoc]
      rw [h_point, hW.map_unipotent_mul v' hv']
    -- Conjugation by `σ` keeps the entries summed by `simpleRootSum`, and `weylRatio` is diagonal.
    have h_sum_left : simpleRootSum (σ * u * σ⁻¹) = simpleRootSum u :=
      sum_congr rfl fun a _ ↦ superdiag_conj_eq hu hσ
    have h_sum_right :
        simpleRootSum v' = simpleRootSum (weylRatio j p q * v * (weylRatio j p q)⁻¹) := by
      -- `besselFrame_castSucc` would rewrite the indices that `superdiag_conj_eq` has to match.
      simp [v', simpleRootSum, ← superdiag_conj_eq hv hσ, -besselFrame_castSucc, weylRatio_inv,
        coe_weylRatio]
    simp only [frameCorrelation, h_left, h_right]
    -- The first scalar leaves the inner product conjugated, that is inverted.
    rw [h_sum_left, h_sum_right, inner_smul_left, inner_smul_right, mul_sub, P.ψ.map_sub_eq_div,
      ← inv_eq_conj (P.norm_psi _), div_eq_mul_inv]
    ring
  · simp [weylRatio, weylElem_mul_left_comm hσ, mul_assoc]
  · -- The kernel is bounded and lives on near points, whose mass on each floor is at most the
    -- finite number `V` given by `floorMassLe_one`.
    obtain ⟨V, hV_ne, hV⟩ : ∃ V : ℝ≥0∞, V ≠ ∞ ∧ ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1 := by
      refine ⟨_, ne_of_lt ?_, Γ.floorMassLe_one⟩
      grw [Γ.volume_ofSize_le]
      finiteness [Γ.loss_ne_top]
    refine ⟨.ofReal (|C| * C) * V ^ (𝔰.n - l), by finiteness, fun g y ↦ ?_⟩
    let near : Set T.G := {σ : T.G | F.IsNear (𝔰.ϱ + 2) (σ * g)}
    let modulus (σ : T.G) : ℝ≥0∞ := ‖⟪W (σ * g), W (weylRatio j p q * (σ * y))⟫_ℂ‖ₑ
    have h_supp : support modulus ⊆ near := fun σ hσ ↦
      hW.isNear_of_ne_zero fun h_zero ↦ hσ (by simp [modulus, h_zero])
    have h_bound (σ : T.G) : modulus σ ≤ .ofReal (|C| * C) := by
      unfold modulus
      grw [← ofReal_norm, norm_inner_le_norm, hC, le_abs_self C, hC]
    calc ∫⁻ σ : T.G, modulus σ ∂F.quotientMeasureFrom l
      _ = ∫⁻ σ : T.G in near, modulus σ ∂F.quotientMeasureFrom l :=
        (setLIntegral_eq_of_support_subset h_supp).symm
      _ ≤ ∫⁻ _ : T.G in near, .ofReal (|C| * C) ∂F.quotientMeasureFrom l := lintegral_mono h_bound
      _ = .ofReal (|C| * C) * F.quotientMeasureFrom l near := setLIntegral_const _ _
      _ ≤ .ofReal (|C| * C) * V ^ (𝔰.n - l) := by
        gcongr
        exact quotientMeasureFrom_isNear_le hV l g
  · -- If `g` is not near, the first factor `W (σ * g)` vanishes for all `σ` in `floorGroup l`.
    by_contra h_far
    refine h_ne (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have h_zero : W (σ * g) = 0 := by
      by_contra hσg
      exact h_far ((hW.isNear_of_ne_zero hσg).of_floorGroup_mul hσ)
    simp [h_zero]

/-- For a place datum F with a gauge and a cut Bessel function W, the function (x, y) ↦ ⟨W(x), W(y)⟩
is a kernel in the sense of `New.Floors.PlaceData.IsPairingKernel` at floor j, with twisting element
1. -/
theorem Gauge.isPairingKernel_frameCorrelation_one {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (j : ℕ) : F.IsPairingKernel j (frameCorrelation W 1) 1 := by
  simpa [weylRatio] using Γ.isPairingKernel_frameCorrelation hk j 1 1

/-- Let the place datum `F` have a gauge and let `W` be a cut Bessel function. For every floor
`j : ℕ`, all sequences of units `p q : ℕ → Aˣ` and every position `x`, the double integral over
floor `j` with the weight `1`, `F.formIntegrand j p q W x 1`, is the product of two correlations
from floor `j` on, `F.partialCorrelationProduct j W x (weylRatio j p q) (weylElem j p)`. -/
lemma PlaceData.partialCorrelationProduct_eq {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ : Gauge F)
    (hW : F.IsCut W) :
    F.partialCorrelationProduct j W x (weylRatio j p q) (weylElem j p) = F.formIntegrand j p q W x
      1 := by
  -- With weight 1 the double integral splits into the averages of the two kernels over floor `j`.
  have h_plain (y z : T.G) : F.partialCorrelation j (frameCorrelation W 1) y z =
      ∫ σ : T.G, F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * y) (σ * z) ∂F.floorMeasure
        j :=
    (Γ.isPairingKernel_frameCorrelation_one hW j).partialCorrelation_eq_integral_floorMeasure
  have h_twisted (y z : T.G) : F.partialCorrelation j (frameCorrelation W (weylRatio j p q)) y z =
      ∫ σ : T.G, F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q)) (σ * y) (σ * z)
        ∂F.floorMeasure j :=
    (Γ.isPairingKernel_frameCorrelation hW j p q).partialCorrelation_eq_integral_floorMeasure
  funext g
  simp [← h_plain, ← h_twisted, integral_conj, partialCorrelationProduct, mul_assoc, formIntegrand,
    integral_const_mul, integral_mul_const]

/-- The form of floor `b` as an integral of products of correlations from floor `b + 1` on. Let the
place datum `F` have a gauge, let `W` be a cut Bessel function whose majorant
`F.formMajorant b p q W`, for sequences of units `p q : ℕ → Aˣ`, has a finite integral against
𝖬 = `F.groupMeasure`, and let φ be measurable with |φ| ≤ 1. Let `F.floorMeasure b` be the image
under `(c, n) ↦ (v c)⁻¹ * n` of the product of `volume.withDensity ρ` and `ζ`, where `v` and `ρ` are
measurable, `ρ` is a.e. finite and `ζ` is carried by
`partialUnitriangularGroup (b + 1) ⊓ floorGroup b`. Write Z(x) for the Gram entry
`T.frameGram x b b`. Let `Ψ c` be, for almost every `c`, the product of `t`, the density
`F.headDensity b p q`, `ρ c`, φ(Z(v c)) and the integral over positions and points of
`F.partialCorrelationProduct (b + 1)` for the twist `weylRatio b p q` and the element
`weylElem b p * v c`. Then `Ψ` is integrable, and its integral is `t` times the form
`F.floorForm b p q W (φ ∘ Z)`. -/
lemma PlaceData.integrable_and_integral_succ_eq_mul_floorForm {W : T.G → EuclideanSpace ℂ I}
    (Γ : Gauge F) (hW : F.IsCut W) (b : Fin 𝔰.n) {ζ : Measure T.G} [SFinite ζ] {v : A → T.G}
    {ρ : A → ℝ≥0∞} {Ψ φ : A → ℂ} {t : ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure ≠ ∞)
    (hζ : ∀ᵐ n : T.G ∂ζ, n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b)
    (hρ : ∀ᵐ c : A, ρ c < ∞)
    (h_conv : F.floorMeasure b = (volume.withDensity ρ).map (fun c : A ↦ (v c)⁻¹) ∗ₘ ζ)
    (hΨ : ∀ᵐ c : A,
      Ψ c = t *
          (F.headDensity b p q * ρ c).toReal •
            (φ (T.frameGram (v c) b b) *
              ∫ z : T.G × T.G, F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q)
                (weylElem b p * v c)
                z.2 ∂F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)))
    (hv : Measurable v := by fun_prop) (hρm : Measurable ρ := by fun_prop) :
    Integrable Ψ ∧ ∫ c : A, Ψ c =
      t * F.floorForm b p q W fun x : T.G ↦ φ (T.frameGram x b b) := by
  -- The substitution `τ = (v c)⁻¹ n σ`, `g' = n σ g` (`n` under `ζ`) shows that the integrand
  -- `succTerm` on floor `b + 1` and the integrand `formTerm` of `formIntegrand` have the same image
  -- measure; Fubini does the rest.
  let χ (x : T.G) : ℂ := φ (T.frameGram x b b)
  have hχ : Measurable χ := by fun_prop [frameGram]
  have hχ_left {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (n * y) = χ y := congrArg φ (frameGram_diag_mul hn y).1
  have hχ_right {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (y * n) = χ y := congrArg φ (frameGram_diag_mul hn y).2
  have h_plain : F.IsPairingKernel b (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW b
  have h_twisted : F.IsPairingKernel b (frameCorrelation W (weylRatio b p q)) (weylRatio b p q) :=
    Γ.isPairingKernel_frameCorrelation hW b p q
  let succTerm : (T.G × T.G) × A → ℂ := fun (z, c) ↦
    χ (v c) * F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q) (weylElem b p * v c) z.2
  let formTerm : ((T.G × T.G) × T.G) × T.G → ℂ := fun (((x, g), σ), τ) ↦
    χ (σ * τ⁻¹) * F.partialCorrelationProduct (b + 1) W x (weylRatio b p q) (σ * weylElem b p * τ⁻¹)
      (σ * g)
  have h_succ_meas : Measurable succTerm := by
    unfold succTerm
    fun_prop [partialCorrelationProduct]
  have h_form_meas : Measurable formTerm := by
    unfold formTerm
    fun_prop [partialCorrelationProduct]
  let ν : Measure (T.G × T.G) :=
    F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)
  let μ_succ : Measure ((T.G × T.G) × A) := ν.prod (volume.withDensity ρ)
  let μ_form : Measure (((T.G × T.G) × T.G) × T.G) :=
    ((F.groupMeasure.prod (F.partialGroupMeasure 0 b)).prod (F.floorMeasure b)).prod
      (F.floorMeasure b)
  have h_invariant (x g σ τ : T.G) {s : T.G}
      (hs : s ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), s * τ) = formTerm (((x, g), σ), τ) := by
    simp [formTerm, partialCorrelationProduct, mul_assoc s, ← mul_assoc σ, hχ_right (inv_mem hs),
      h_twisted.partialCorrelation_mul_left (b : ℕ).le_succ hs]
  have h_subst (x g : T.G) (c : A) {σ n : T.G} (hσ : σ ∈ floorGroup b)
      (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), (v c)⁻¹ * n * σ) = succTerm ((x, n * σ * g), c) := by
    simp [formTerm, succTerm, partialCorrelationProduct, weylElem_mul_left_comm hn.2,
      weylElem_mul_left_comm hσ, h_plain.partialCorrelation_mul_left (b : ℕ).le_succ hn,
      hχ_left (inv_mem hn), mul_assoc]
  -- For fixed `x`, `g`, `σ`: translate `τ` by `σ`, then expand `F.floorMeasure b` by `h_conv`.
  have h_fiber {f : ℂ → ℝ≥0∞} (hf : Measurable f) (x g : T.G) {σ : T.G} (hσ : σ ∈ floorGroup b) :
      ∫⁻ n : T.G, ∫⁻ c : A, f (succTerm ((x, n * σ * g), c)) ∂volume.withDensity ρ ∂ζ =
        ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
    calc
      _ = ∫⁻ n : T.G, ∫⁻ c : A, f (formTerm (((x, g), σ), (v c)⁻¹ * n * σ))
            ∂volume.withDensity ρ ∂ζ :=
        lintegral_congr_of_ae_imp hζ fun n hn ↦ by simp only [h_subst x g _ hσ hn]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ * σ)) ∂F.floorMeasure b := by
        rw [h_conv, lintegral_mconv_symm (by fun_prop)]
        exact lintegral_congr fun n ↦ by rw [lintegral_map (by fun_prop) (by fun_prop)]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
        lintegral_floorMeasure_mul_right (f := fun τ : T.G ↦ f (formTerm (((x, g), σ), τ))) le_rfl
          (fun s hs τ ↦ congrArg f (h_invariant x g σ τ hs))
          ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hσ, hσ⟩
  have h_law : ProbabilityTheory.IdentDistrib succTerm formTerm μ_succ μ_form := by
    refine ⟨h_succ_meas.aemeasurable, h_form_meas.aemeasurable, ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf h_succ_meas, lintegral_map hf h_form_meas]
    -- Write both sides as iterated integrals over `x`, `g`, `σ` and the remaining variables.
    -- (As a discharger, `fun_prop` needs `with_unfolding_all` to treat the inner integrals.)
    simp (disch := with_unfolding_all fun_prop) only [μ_succ, μ_form, ν, lintegral_prod,
      lintegral_mconv_symm]
    refine lintegral_congr fun x ↦ lintegral_congr fun g ↦ ?_
    exact lintegral_congr_of_ae_imp ae_floorMeasure_mem fun σ hσ ↦ h_fiber hf x g hσ
  -- As `‖χ‖ ≤ 1`, the integral of `‖formTerm‖` is at most that of `F.formMajorant`.
  have h_form_le : ∫⁻ z : ((T.G × T.G) × T.G) × T.G, ‖formTerm z‖ₑ ∂μ_form ≤
      ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure := by
    have hχ_le (y : T.G) : ‖χ y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ofReal_le_one.2 (hφ_le _)
    simp (disch := with_unfolding_all fun_prop) only [μ_form, lintegral_prod]
    refine lintegral_mono fun x ↦ lintegral_mono fun g ↦ ?_
    simp only [formTerm, enorm_mul]
    grw [hχ_le]
    -- The remaining double integral over floor `b` splits into the two factors `pivotL1Norm`.
    simp only [one_mul, pivotL1Norm, partialCorrelationProduct, enorm_mul, enorm_conj,
      _root_.mul_inv_rev,
      inv_inv, mul_assoc, inv_mul_cancel_left]
    exact (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).le
  have h_form_int : Integrable formTerm μ_form :=
    ⟨h_form_meas.aestronglyMeasurable, h_form_le.trans_lt h_fin.lt_top⟩
  have h_succ_int : Integrable succTerm μ_succ := h_law.integrable_iff.2 h_form_int
  constructor
  · have h_int : Integrable fun c : A ↦ (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν :=
      (integrable_withDensity_iff_integrable_smul' hρm hρ).1 h_succ_int.integral_prod_right
    simpa [succTerm, χ, ν, integrable_congr hΨ, mul_assoc, integral_const_mul] using
      (h_int.const_mul _).const_mul t
  · -- The integrals of `succTerm` and `formTerm` are equal; Fubini gives the two sides.
    have h_fubini : ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν =
        ∫ z : T.G × T.G, ∫ σ : T.G, ∫ τ : T.G, formTerm ((z, σ), τ) ∂F.floorMeasure b
          ∂F.floorMeasure b ∂F.groupMeasure.prod (F.partialGroupMeasure 0 b) := by
      have h_eq : ∫ z, succTerm z ∂μ_succ = ∫ z, formTerm z ∂μ_form := h_law.integral_eq
      rwa [integral_prod_symm _ h_succ_int, integral_prod _ h_form_int,
        integral_prod _ h_form_int.integral_prod_left,
        integral_withDensity_eq_integral_toReal_smul hρm hρ] at h_eq
    calc ∫ c : A, Ψ c
      _ = t * ((F.headDensity b p q).toReal *
          ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν) := by
        simp [succTerm, χ, ν, integral_congr_ae hΨ, mul_assoc, integral_const_mul]
      _ = t * F.floorForm b p q W χ := by
        simp only [h_fubini, formTerm, floorForm, formIntegrand]

/-- Descent. Let the place datum F have a gauge, let W be a cut Bessel function, `p q : ℕ → Aˣ`
sequences of units and a < ϱ. Let the majorant `F.formMajorant a p q W` have a finite integral
against 𝖬 = `F.groupMeasure`, and let φ be a measurable function on A with |φ| ≤ 1. Then
c ↦ φ(c) · t · 𝓘_{a+1}((p, c), (q, c); 1) is integrable, with integral t · 𝓘_a(p, q; φ(Z_{a,a})).
Here 𝓘_j(p, q; ω) is `F.floorForm j p q W ω`, (p, c) is p with the entry a replaced by c, and
Z_{a,a}(x) = h(f_a, x f_a) is a diagonal entry of `T.frameGram x`. -/
theorem Gauge.integral_weight_mul_floorForm_succ {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ) {φ : A → ℂ} (hφ : Measurable φ)
    (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      φ c * (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ φ (T.frameGram x a.castSucc a.castSucc) := by
  -- This is `integrable_and_integral_succ_eq_mul_floorForm` for the big cell: `F.floorMeasure a` is
  -- the law of `(floorWeyl a c)⁻¹ * n`, for `c` with the density `ρ` and `n` under
  -- `heisenbergMeasure a`.
  have h_cell : F.floorMeasure a.castSucc =
      (volume.withDensity fun c : A ↦ P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))).map
        (fun c : A ↦ (floorWeyl a.castSucc c)⁻¹) ∗ₘ heisenbergMeasure a.castSucc :=
          ite_eq_left a.isLt
  refine integrable_and_integral_succ_eq_mul_floorForm Γ hk a.castSucc hφ hφ_le h_fin
    (ae_mem_floorUnipotent.mono fun n hn ↦ ⟨unipotentBelow_le_partialUnitriangularGroup hn.2, hn.1⟩)
    (ae_isUnit.mono ?_) h_cell (ae_isUnit.mono ?_)
  · rintro _ ⟨c, rfl⟩
    simp [Ne.lt_top]
  · -- At a unit `c` the integrand is the one of `integrable_and_integral_succ_eq_mul_floorForm`:
    -- the Weyl element of floor `a + 1` is `weylElem a p * floorWeyl a c`, the twist `weylRatio` is
    -- unchanged, `floorWeyl a c` has Gram entry `c`, and the new factor of `headDensity` gives the
    -- density `ρ c`.
    rintro _ ⟨c, rfl⟩
    have h_density : F.headDensity (a + 1) (update p a c) (update q a c) =
        F.headDensity a p q * P.modulus (c : A) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) := by
      simp [headDensity, ← sq, LT.lt.ne, ← rpow_two, -rpow_ofNat, field, prod_range,
        Fin.prod_univ_castSucc]
    have h_weyl : (weylElem (a + 1) (update p a c) : T.G) = weylElem a p * floorWeyl a (c : A) := by
      simp [weylElem_succ, (commute_weylElem _).eq]
    have h_ratio : (weylRatio (a + 1) (update p a c) (update q a c) : T.G) = weylRatio a p q := by
      simp [weylRatio, weylElem_succ, mul_assoc]
    have h_form : F.floorForm (a + 1) (update p a c) (update q a c) W 1 =
        (F.headDensity (a + 1) (update p a c) (update q a c)).toReal *
          ∫ z : T.G × T.G, F.partialCorrelationProduct (a + 1) W z.1 (weylRatio a p q)
            (weylElem a p * floorWeyl a (c : A)) z.2
            ∂F.groupMeasure.prod (F.partialGroupMeasure 0 (a + 1)) := by
      simp only [floorForm, ← h_weyl, ← h_ratio, ← partialCorrelationProduct_eq Γ hk]
    have h_stack : F.partialGroupMeasure 0 (a + 1) =
        (heisenbergMeasure a ∗ₘ F.floorMeasure a) ∗ₘ F.partialGroupMeasure 0 a := descConv_succ a
    simp only [Fin.val_castSucc, unitOrOne_val, h_form, h_density, h_stack, frameGram_floorWeyl,
      Complex.real_smul]
    ring

/-- Descent for a character: the case φ(c) = ψ(ηc) of
`New.Floors.Gauge.integral_weight_mul_floorForm_succ`, for a cut Bessel function `W` whose majorant
on floor `a` has a finite integral against `F.groupMeasure`. As a function of the common entry `c`
of `p` and `q` at `a`, ψ(ηc) times `t` times the form of floor `a + 1` with weight `1` is
integrable, and its integral is `t` times the form of floor `a` with the weight ψ(η Z(x)), where
Z(x) is the Gram entry `T.frameGram x a a`. -/
theorem Gauge.integral_psi_mul_floorForm_succ (Γ : Gauge F) (hW : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ)
    (η : A) (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      ψ (η * c) *
        (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ ψ (η * T.frameGram x a.castSucc a.castSucc) :=
  Γ.integral_weight_mul_floorForm_succ hW a t (φ := fun c : A ↦ ψ (η * c)) (by fun_prop)
    (fun c ↦ (P.norm_psi (η * c)).le) h_fin

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.OneFrame
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`. Suppose that for every point z the
θ_l-integral of u(σz) over the σ with σz near at `l + 1` is at most `K`, and that ‖k_{l+1}(σg,
σy)‖² ≤ u(σg)·v(σ) for σ in `floorGroup l`, with `u` and `v` measurable. Then the square of
`F.pivotL1Norm l k g y`, the θ_l-integral of ‖k_{l+1}(σg, σy)‖, is at most `K` times the
θ_l-integral of `v`. -/
lemma pivotL1Norm_sq_le (hk : F.IsPairingKernel j k d) {u v : T.G → ENNReal}
    (h_mass : F.FloorMassLe l K u)
    (h_bound : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ * g) * v σ)
    (hu : Measurable u := by fun_prop) (hv : Measurable v := by fun_prop) :
    F.pivotL1Norm l k g y ^ 2 ≤ K * ∫⁻ σ : T.G, v σ ∂F.floorMeasure l := by
  classical
  -- `F.floorMeasure l` lives on `floorGroup l`, so the integrand may be cut to that group; the cut
  -- function `f` vanishes outside the set `N` on which `h_mass` bounds the integral of `u`.
  let f : T.G → ENNReal :=
    indicator (T.floorGroup l) fun σ ↦ ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ
  let N : Set T.G := {σ | F.IsNear (l + 1) (σ * g)}
  have h_supp : f.support ⊆ N := by
    intro σ hσ
    obtain ⟨-, h_ne⟩ := indicator_apply_ne_zero.1 hσ
    exact hk.isNear_of_partialCorrelation_ne_zero (enorm_ne_zero.1 h_ne)
  have h_sq (σ : T.G) : f σ ^ 2 ≤ u (σ * g) * v σ := by
    by_cases hσ : σ ∈ floorGroup l
    · simpa [f, hσ] using h_bound σ hσ
    · simp [f, hσ]
  calc
    F.pivotL1Norm l k g y ^ 2 = (∫⁻ σ in N, f σ ∂F.floorMeasure l) ^ 2 := by
      rw [setLIntegral_eq_of_support_subset h_supp, lintegral_floorMeasure_congr rfl eqOn_indicator,
        pivotL1Norm]
    _ ≤ (∫⁻ σ in N, u (σ * g) ∂F.floorMeasure l) * ∫⁻ σ in N, v σ ∂F.floorMeasure l :=
      sq_lintegral_le (by fun_prop) (by fun_prop) h_sq
    _ ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by grw [h_mass g, setLIntegral_le_lintegral]

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`, without a weight: if for every `g` the σ
with σ g near at `l + 1` have θ_l-mass at most `K` (`F.FloorMassLe l K 1`), where
θ_l = `F.floorMeasure l`, then the square of `F.pivotL1Norm l k g y` is at most `K` times the
θ_l-integral of ‖`F.partialCorrelation (l + 1) k (σ * g) (σ * y)`‖². -/
lemma pivotL1Norm_sq_le_of_floorMassLe_one (hk : F.IsPairingKernel j k d)
    (h_mass : F.FloorMassLe l K 1) :
    F.pivotL1Norm l k g y ^ 2 ≤
      K * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure l :=
  hk.pivotL1Norm_sq_le h_mass fun _ _ ↦ (one_mul _).ge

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

/-! ### The bound for one frame -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- One floor up. Let `Γ` be a gauge (size bounds for the place data `F`), `k` a pairing kernel for
`F` whose twist `d` commutes with G^(j) = `floorGroup j`, and `j ≤ l ≤ ϱ`. The cut square
`Γ.cutSquare k l g y` is the squared modulus of the correlation `k` above floor `l`. It is set to
zero where the positions of `(g, y)` in the position ball have measure zero. Its integral over `n`
against `heisenbergMeasure l`, taken at `(g, n * y)`, is at most the step cost `Γ.climbConst l`
times the integral of `Γ.cutSquare k (l + 1)` at `(σ * g, σ * y)` against `F.floorMeasure (l + 1)`.
Below the top floor this is Parseval's formula; on the top floor it is Cauchy–Schwarz on
H = `T.besselH`. -/
lemma Gauge.lintegral_cutSquare_le (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ) (g y : T.G) :
    ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ≤
      Γ.climbConst l *
        ∫⁻ σ : T.G, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) := by
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  by_cases h_closeMass : Γ.closeMass (l + 1) g y = 0
  · -- Then `Γ.closeMass l g (n * y) = 0` for almost every `n`, since the measure of the
    -- unipotent group of the first `l + 1` floors is that of the first `l` floors convolved with
    -- `heisenbergMeasure l`.
    have h_meas : Measurable fun n : T.G ↦ Γ.closeMass l g (n * y) := by
      unfold closeMass
      fun_prop
    have h_zero : ∫⁻ n : T.G, Γ.closeMass l g (n * y) ∂heisenbergMeasure l = 0 := by
      simpa (disch := fun_prop) [closeMass, ascConv, lintegral_mconv_symm, mul_assoc]
        using h_closeMass
    calc ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l
        ≤ ∫⁻ n : T.G, ∞ * Γ.closeMass l g (n * y) ∂heisenbergMeasure l :=
          lintegral_mono fun n ↦ inf_le_left
      _ = 0 := by rw [lintegral_const_mul _ h_meas, h_zero, mul_zero]
      _ ≤ _ := zero_le
  -- Otherwise the truncation on the right does nothing: by `closeMass_mul_mul` the mass of the
  -- position ball is the same at `σ g`, `σ y`.
  suffices h_uncut :
      ∫⁻ n : T.G, (∞ * Γ.closeMass l g (n * y)) ⊓ ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ ^ 2
          ∂heisenbergMeasure l ≤
        Γ.climbConst l * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1 + 1) k (σ * g) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (l + 1) by
    simpa +contextual only [cutSquare, Γ.closeMass_mul_mul
      (ascConv_heisenbergMeasure_dirac_comm _ _),
      top_mul h_closeMass, top_inf_eq] using h_uncut
  unfold climbConst
  split_ifs with hlϱ
  · -- Below the top floor this is Parseval, `Gauge.parseval_heisenbergMeasure_le`, at the
    -- frequency `F.levelUnit⁻¹`; on `floorUnipotent l` the function `Γ.cutSquare k l g (· * y)`
    -- vanishes off the set `S`.
    let a : Fin 𝔰.ϱ := ⟨l, hlϱ⟩
    let S : Set T.G :=
      {n ∈ floorUnipotent l | n * y ∈ Γ.closeBelow l g ∧ F.IsNear (l + 1) g}
    have h_twist (s : T.G) (hs : s ∈ floorUnipotent l) :
        F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ 0)) =
          F.levelUnit⁻¹.val * simpleRootSum s := by
      simp [hK.conj_eq_self _ (floorGroup_anti hjl hs.1), simpleRootSum_eq_zero_of_mem_besselH]
    have h_supp (n : T.G) (hn : n ∈ floorUnipotent l) (h_ne : Γ.cutSquare k l g (n * y) ≠ 0) :
        n ∈ S := by
      obtain ⟨h_mass, h_up⟩ : Γ.closeMass l g (n * y) ≠ 0 ∧
          F.partialCorrelation (l + 1) k g (n * y) ≠ 0 := by
        simpa [cutSquare] using h_ne
      obtain ⟨ν, hν, h_pos⟩ : ∃ ν ∈ unipotentBelow l,
          Γ.positionsOfSize.indicator (1 : T.G → ℝ≥0∞) (g⁻¹ * (ν * (n * y))) ≠ 0 :=
        exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_mass
      exact ⟨hn, ⟨ν, hν, Set.mem_of_indicator_ne_zero h_pos⟩,
        hK.isNear_of_partialCorrelation_ne_zero h_up⟩
    have h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
        ∃ ν ∈ unipotentBelow (a + 1), Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
          ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
            CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
            F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
      rintro n₀ ⟨hn₀, ⟨ν₀, hν₀, hy₀⟩, h_near⟩
      obtain ⟨t, ht, ν, hν, h_size, h_lift⟩ := Γ.exists_centre_of_isNear a h_near hn₀ hν₀ hy₀
      exact ⟨t, ht, ν, hν, h_size, fun n ⟨hn, h_close, _⟩ ↦ h_lift n hn h_close⟩
    refine (Γ.parseval_heisenbergMeasure_le a (ξ := F.levelUnit⁻¹) (u := F.levelUnit) (ε := 0)
      (C := 1)
      (hK.mono (hjl.trans l.le_succ)) g y h_twist
      (fun n hn h_ne ↦ ⟨h_supp n hn h_ne, by simp [a, cutSquare]⟩) h_centre).trans ?_
    -- The constant of Parseval's inequality is `Γ.floorConst l`.
    have h_freq : P.modulus (F.levelUnit⁻¹.val * F.levelUnit.val) = 1 := by simp
    have h_exp : 100 * 𝔰.n * (1 + 17 + 31) = 4900 * 𝔰.n := by ring
    rw [h_freq, h_exp, div_one, one_mul, floorConst]
    exact le_of_eq (by ring)
  · -- On the top floor `heisenbergMeasure l` is the unit mass, and Cauchy–Schwarz costs the
    -- constant 1.
    have hl_top : l = 𝔰.ϱ := by lia
    obtain ⟨-, -, h_mass⟩ := F.measureH_mem_and_invariant_and_le_one
    have h_vol : F.FloorMassLe (l + 1) 1 1 := fun g' ↦ by
      have h_le : F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g') ∈ F.boxSet} ≤ 1 := h_mass g'
      -- Without `Subtype.exists` both sets keep the same form.
      simpa [IsNear, hl_top, -Subtype.exists] using h_le
    grw [heisenbergMeasure_eq_dirac_one (by lia),
      ← hK.pivotL1Norm_sq_le_of_floorMassLe_one h_vol, ← hK.enorm_partialCorrelation_le]
    simp

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealPlaceGauge
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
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

/-- A chosen constant c in [0, ∞] with 𝖬 = c · dy, where 𝖬 is the product `groupMeasure` of the
measures of all floors of the place datum at ℂ and dy is the Haar measure `volume` on G₁. -/
def RealPlaceSizes.haarRatio : ℝ≥0∞ :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open _root_.GRHReadable.New.Fock _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder _root_.ProbabilityTheory _root_.Complex _root_.EuclideanSpace _root_.GRHReadable.New.Floors.Size

/-- The polydisc of radius `r` in `ι → ℂ` has volume `(π r²) ^ card ι`. -/
lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr, ofReal_pow (by positivity), ofReal_mul pi_pos.le,
    ofReal_pow hr, ← NNReal.coe_real_pi, ofReal_coe_nnreal, mul_comm]
  simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ]

/-- If the rank of `C` plus `d` is at most the number of columns of `C`, then some `d` columns of a
unitary matrix `Q` lie in the kernel of `C`. -/
lemma exists_unitary_mul_submatrix_eq_zero {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) {d : ℕ} (hd : C.rank + d ≤ card ι) :
    ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = d ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 := by
  -- Take eigenvectors of `Cᴴ * C` with eigenvalue `0`.
  have H : (Cᴴ * C).IsHermitian := C.isHermitian_conjTranspose_mul_self
  have h_rank : C.rank = card {i : ι // H.eigenvalues i ≠ 0} := by
    rw [← H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  obtain ⟨D, hD, D_card⟩ : ∃ D ⊆ ({i | H.eigenvalues i = 0} : Finset ι), D.card = d :=
    Finset.exists_subset_card_eq (by grind [card_subtype_compl, card_subtype])
  refine ⟨H.eigenvectorUnitary, D, D_card, ?_⟩
  rw [← conjTranspose_mul_self_mul_eq_zero]
  ext a i
  have h_eig : H.eigenvalues i = 0 := by simpa using hD i.2
  have h_ker : (Cᴴ * C) *ᵥ ⇑(H.eigenvectorBasis i) = 0 := by
    rw [H.mulVec_eigenvectorBasis, h_eig, zero_smul]
  exact congrFun h_ker a

/-- Let `Q` be a unitary matrix and `D` a nonempty set of indices. Send `u` to the squared length of
the coordinates in `D` of `Qᴴ u` and to the other coordinates. This carries Lebesgue measure to the
product of Lebesgue measure and the measure on `r > 0` with density
`sphereDensity #D r / 2 = π ^ #D r ^ (#D - 1) / (#D - 1)!`. -/
lemma measurePreserving_normSq_prod_compl {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ (Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (star Q).2))
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun i : D ↦ w i, fun i : {i : ι // i ∉ D} ↦ w i)) volume volume := by
    have h_pi := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
    rwa [Subsingleton.elim (Subtype.fintype (· ∈ D)) inferInstance] at h_pi
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- If the entries of `u` have modulus at most `R` and `Q` is unitary, then the entries of `Qᴴ u`
have modulus at most `card ι * R`. -/
lemma norm_unitary_conjTranspose_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by
  calc ‖(Q.valᴴ *ᵥ u) i‖ ≤ ∑ k : ι, ‖star (Q.val k i) * u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, 1 * R := by
        gcongr with k
        grw [norm_mul, norm_star, entry_norm_bound_of_unitary Q.2, hu k]
    _ = card ι * R := by simp

/-- The integral of `(36 / r) ^ s` over `0 < r ≤ R` against the density
`sphereDensity (s + 1) r / 2 = π ^ (s + 1) r ^ s / s!` is at most `4 * 3 ^ 144 * R`. -/
lemma setLIntegral_inv_pow_sphereDensity_le (s : ℕ) (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
  have integrand_le (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
      (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤ ENNReal.ofReal (4 * 3 ^ 144) := by
    rw [← ofReal_inv_of_pos (by positivity), ← ofReal_pow (by positivity),
      ← ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    calc sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
          simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
          field
      _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
      _ ≤ 4 * rexp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
      _ = 4 * rexp 1 ^ 144 := by norm_num [exp_one_pow]
      _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]
  rw [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc _ ≤ ∫⁻ r : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
          (ENNReal.ofReal (r / 36))⁻¹ ^ s :=
        lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
    _ ≤ ∫⁻ _r : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ integrand_le r hr.1
    _ = ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- Let n = `𝔰.n` = ϱ + 1; the shape 𝔰 enters only through this number. Let C be a matrix with
s + 1 + 3 n ≤ L columns and rank at most 3 n, and let L ≥ 4. The kernel of C contains orthonormal
vectors, the columns of a matrix O, such that for every j the integral of (36 / |Oᴴ u|²)^s over the
u with entries of modulus at most L^j is at most (L²)^(99 n (j+1)). -/
lemma exists_orthonormal_ker_lintegral_le {𝔰 : Shape} {s : ℕ} {L : ℝ} {m ι : Type}
    [Fintype m] [Fintype ι] [DecidableEq ι] (C : Matrix m ι ℂ)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (hrank : C.rank ≤ 3 * 𝔰.n) (hL : card ι ≤ L) :
    ∃ (D : Finset ι) (O : Matrix ι D ℂ),
      C * O = 0 ∧ Oᴴ * O = 1 ∧
      ∀ j : ℕ,
        ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
            (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
          (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  -- The columns of `O` are `s + 1` columns of a unitary matrix `Q`. Pass to the basis `Q`; of the
  -- coordinates in `D` keep only `|Oᴴ u|²`, of law `μ`. The integral splits as a product.
  obtain ⟨Q, D, D_card, hCO⟩ : ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = s + 1 ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 :=
    exists_unitary_mul_submatrix_eq_zero C (by lia)
  set O : Matrix ι D ℂ := Q.val.submatrix id (↑)
  have hO : Oᴴ * O = 1 := by
    have hQ : Q.valᴴ * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hQ]
    exact submatrix_one _ Subtype.val_injective
  refine ⟨D, O, hCO, hO, fun j ↦ ?_⟩
  have : Nonempty D := (D.card_pos.1 (by lia)).coe_sort
  have hL_pos : 0 < L := by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)
  let Φ (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
    (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖, fun i ↦ (Q.valᴴ *ᵥ u) i)
  have h_coord (u : ι → ℂ) : Oᴴ *ᵥ u = fun i : D ↦ (Q.valᴴ *ᵥ u) i := rfl
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) := by
    simpa only [Φ, μ, h_coord, card_coe, D_card] using measurePreserving_normSq_prod_compl Q D
  let R : ℝ := L * (L * L ^ j) ^ 2
  let B : Set ({i : ι // i ∉ D} → ℂ) := closedBall 0 (L * L ^ j)
  have box_subset : {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' Iic R ×ˢ B := by
    intro u hu
    have coord_le (i : ι) : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * L ^ j := by
      grw [norm_unitary_conjTranspose_mulVec_le Q hu i, hL]
    refine ⟨?_, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ coord_le i)⟩
    calc ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ = ∑ i : D, ‖(Q.valᴴ *ᵥ u) i‖ ^ 2 := by
          rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm, norm_sq_eq, h_coord]
      _ ≤ ∑ _i : D, (L * L ^ j) ^ 2 := by
          gcongr with i
          exact coord_le i
      _ = D.card * (L * L ^ j) ^ 2 := by simp
      _ ≤ L * (L * L ^ j) ^ 2 := by grw [D.card_le_univ, hL]
  have hB : volume B = ENNReal.ofReal ((π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)) := by
    have h_compl : card {i : ι // i ∉ D} = 3 * 𝔰.n := by simp [hcard, D_card]
    rw [volume_closedBall_pi_complex (by positivity), h_compl]
  have const_le : 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) ≤
      (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
    have h3 : 3 ≤ L := by linarith
    have h_exp : 145 + (2 * j + 3) * (3 * 𝔰.n + 1) ≤ 2 * (99 * 𝔰.n * (j + 1)) := by
      nlinarith only [Nat.succ_pos 𝔰.ϱ, show 𝔰.n = 𝔰.ϱ + 1 from rfl]
    calc 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)
        ≤ L * L ^ 144 * R * (L * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) := by
          gcongr
          exact pi_le_four.trans h4
      _ = L ^ (145 + (2 * j + 3) * (3 * 𝔰.n + 1)) := by
          simp only [R]
          ring
      _ ≤ L ^ (2 * (99 * 𝔰.n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_exp
      _ = (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := pow_mul ..
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' Iic R ×ˢ B, (ENNReal.ofReal ((Φ u).1 / 36))⁻¹ ^ s :=
      lintegral_mono_set box_subset
    _ = ∫⁻ p in Iic R ×ˢ B, (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s ∂μ.prod volume :=
      hΦ.setLIntegral_comp_preimage (f := fun p ↦ (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s)
        (measurableSet_Iic.prod measurableSet_closedBall) (by fun_prop)
    _ = (∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) * volume B := by
      rw [← prod_restrict, lintegral_prod_symm _ (by fun_prop)]
      simp
    _ ≤ ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R * volume B := by
      grw [setLIntegral_inv_pow_sphereDensity_le]
    _ ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
      rw [hB, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_pow hL_pos.le,
        ← ofReal_pow (by positivity)]
      exact ofReal_le_ofReal const_le

/-- The box size `ρ` is at least 4, being at least 8 times the rank. -/
lemma RealPlaceSizes.four_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ := by
  have hr : (1 : ℝ) ≤ 𝔰.r := by exact_mod_cast card_pos_iff.2 ⟨𝔰.besselFrame 𝔰.top⟩
  linarith [hF.eight_mul_r_le_rho]

/-- Let `e = orthonormalPart` be the matrix whose columns are the free orthonormal basis vectors of
the place datum at `ℂ`, and let `g` be in the unitary group `G₁` of the form of matrix `J₁`. If `J₁`
fixes `g e w`, then `g e w` and `w` have the same Euclidean length. -/
lemma RealPlaceSizes.norm_sq_mulVec_of_fixed (hF : RealPlaceSizes 𝔰 ρ s b) (g : 𝔰.G₁)
    (w : hF.complexData.FreeIndex → ℂ)
    (h_fix :
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w) :
    ‖toLp 2 (g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have he : eᴴ * (𝔰.J₁ * e) = 1 := by
    ext
    simp [e, complexBasis, mul_apply, splitGram, middleGram, Matrix.one_apply, PlaceData.freeIndex,
      Subtype.val_inj]
  calc ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ^ 2
      = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ g.val.val *ᵥ e *ᵥ w‖ := by
        rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
    _ = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w‖ := by rw [h_fix]
    _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
    _ = ‖star w ⬝ᵥ w‖ := by simp [he]

/-- At a real place, with `⟨u, v⟩ = star u ⬝ᵥ J₁ v`, the numbers `⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩` for two
close pairs `(ω₁, ω₂)` and `(ω'₁, ω'₂)`, which form the set `productDifferences`, have modulus at
most `1`. -/
lemma RealPlaceSizes.norm_le_of_mem_productDifferences (hF : RealPlaceSizes 𝔰 ρ s b) {c : ℂ}
    (hc : c ∈ hF.complexData.productDifferences) : ‖c‖ ≤ 1 := by
  obtain ⟨⟨ω₁, ω₂⟩, h_close, ⟨ω₁', ω₂'⟩, h_close', rfl⟩ := hc
  have form_le (u v : 𝔰.BesselIndex → ℂ) :
      ‖star u ⬝ᵥ 𝔰.J₁ *ᵥ v‖ ≤ (‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2) / 2 := by
    rw [dotProduct_comm]
    refine (norm_inner_J₁_le (v := toLp 2 u) (w := toLp 2 v)).trans ?_
    linarith [two_mul_le_add_sq ‖toLp 2 u‖ ‖toLp 2 v‖]
  change ‖toLp 2 ω₁‖ ^ 2 + ‖toLp 2 ω₂‖ ^ 2 < 1 at h_close
  change ‖toLp 2 ω₁'‖ ^ 2 + ‖toLp 2 ω₂'‖ ^ 2 < 1 at h_close'
  simp only [complexData_levelUnit, inv_one, Units.val_one, one_mul]
  grw [norm_sub_le, form_le, form_le]
  linarith

/-- Assume the numerical hypotheses `hF`, and let `e = orthonormalPart` embed the span `X'` of the
free orthonormal basis vectors of the place datum at `ℂ` into the space. The common vectors are the
`w` in `X'` with `v w = 0` and `|x⁻¹ e w|² + |(x y)⁻¹ e w|² < 1`. Let the columns of `O` be
orthonormal, killed by `v`, and carried by `x⁻¹ e` and `(x y)⁻¹ e` into the space on which `J₁` is
the identity. If `r = |Oᴴ u|²` is not `0`, the products `⟨u, w⟩` with the common vectors `w` cover
the closed disc of radius `|Oᴴ u| / 2`. -/
lemma RealPlaceSizes.closedBall_subset_image_commonVectors (hF : RealPlaceSizes 𝔰 ρ s b)
    {D : Type} [Fintype D] [DecidableEq D] {x y : 𝔰.G₁}
    {v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ}
    {O : Matrix hF.complexData.FreeIndex D ℂ}
    (hO : Oᴴ * O = 1) (hv : v * O = 0)
    (h_fix : ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁), ∀ t : D → ℂ,
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t)
    {u : hF.complexData.FreeIndex → ℂ} {r : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r)
    (hr_ne : r ≠ 0) :
    closedBall 0 (|√‖r‖| / 2) ⊆ (fun w : hF.complexData.FreeIndex → ℂ ↦ star u ⬝ᵥ w) ''
      hF.complexData.commonVectors x y v := by
  intro t ht
  rw [mem_closedBall_zero_iff] at ht
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  -- The multiple `w` of `O Oᴴ u` with `⟨u, w⟩ = t` has length at most `1 / 2`.
  let w : hF.complexData.FreeIndex → ℂ := O *ᵥ (t / r) • Oᴴ *ᵥ u
  have h_adj (z : hF.complexData.FreeIndex → ℂ) (z' : D → ℂ) :
      star z ⬝ᵥ O *ᵥ z' = star (Oᴴ *ᵥ z) ⬝ᵥ z' := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have h_prod : star u ⬝ᵥ w = t := by
    rw [h_adj, dotProduct_smul, hr, smul_eq_mul, div_mul_cancel₀ t hr_ne]
  have h_len : ‖star w ⬝ᵥ w‖ ≤ 4⁻¹ := by
    have h_back : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by rw [mulVec_mulVec, hO, one_mulVec]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_ne
    calc ‖star w ⬝ᵥ w‖ = ‖star (t / r) * (t / r * r)‖ := by
          rw [h_adj, h_back, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul,
            smul_eq_mul]
      _ = ‖t‖ ^ 2 / ‖r‖ := by
          rw [div_mul_cancel₀ t hr_ne, norm_mul, norm_star, norm_div]
          ring
      _ ≤ (|√‖r‖| / 2) ^ 2 / ‖r‖ := by gcongr
      _ = 4⁻¹ := by
          rw [div_pow, sq_abs, sq_sqrt hr_pos.le]
          field
  refine ⟨w, ⟨by simp [w, hv], ?_⟩, h_prod⟩
  change ‖toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 + ‖toLp 2 ((x * y)⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 < 1
  rw [hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inl rfl) _),
    hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inr rfl) _)]
  linarith

/-- A closed disc of radius `R ≥ 0` in `ℂ` has area `π R²`. -/
lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- For `t > 0`, a set `W ⊆ ℂ` that contains the closed disc of radius `√t / 2` about `0` has
`(volume W)⁻¹` at most `36 / t`. -/
lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : closedBall 0 (√t / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  calc ENNReal.ofReal (t / 36) ≤ ENNReal.ofReal (π * (√t / 2) ^ 2) := by
        rw [div_pow, sq_sqrt ht.le]
        exact ofReal_le_ofReal (by nlinarith [pi_gt_three])
    _ = volume (closedBall (0 : ℂ) (√t / 2)) :=
        (volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)).symm
    _ ≤ volume W := measure_mono hW

/-- For `t > 0`, a subset of the disc of radius `2 / √t` in `ℂ` has area at most `36 / t`. -/
lemma volume_le_of_subset_closedBall {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : W ⊆ closedBall 0 (2 / √t)) : volume W ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  calc volume W ≤ volume (closedBall (0 : ℂ) (2 / √t)) := measure_mono hW
    _ = ENNReal.ofReal (π * (2 / √t) ^ 2) :=
        volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)
    _ = ENNReal.ofReal (4 * π / t) := by
        rw [div_pow, sq_sqrt ht.le]
        ring_nf
    _ ≤ ENNReal.ofReal (36 / t) := by
        gcongr
        linarith [pi_le_four]
    _ = (ENNReal.ofReal (t / 36))⁻¹ := by
        rw [← ofReal_inv_of_pos (by positivity), inv_div]

/-- The Gram matrix `J₁` swaps `e_a` with `e*_a`, fixes the `x_i` and negates `z`. So it fixes a
vector `w` with equal coordinates at `e_a` and `e*_a` and with coordinate `0` at `z`. -/
lemma J₁_mulVec_eq_self_of_apply_eq {w : 𝔰.BesselIndex → ℂ}
    (h_pair : ∀ a : Fin 𝔰.ϱ, w (inl a) = w (eStar a)) (h_z : w (inr (inl (inr ()))) = 0) :
    𝔰.J₁ *ᵥ w = w := by
  ext k
  obtain a | (i | ⟨⟩) | a := k <;>
    simp [mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply, h_pair, h_z]

/-- At `ℂ` the span `X'` of the free orthonormal basis vectors has rank `s + 1 + 3 n`. -/
lemma RealPlaceSizes.card_freeIndex_complexData (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex = s + 1 + 3 * 𝔰.n := by
  have h_block : hF.complexData.blockRank = 2 := rfl
  have h_index : card {i : 𝔰.κ // i ≠ 𝔰.k₀} = s + 3 * 𝔰.n + 5 := by simp [hF.k_eq]
  rw [card_fin, h_block, h_index]
  lia

/-- For the place datum `hF.complexData` at `ℂ`, the number of indices in `FreeIndex` (the
orthonormal basis vectors left when two blocks are set aside) is at most the box radius `ρ`. -/
lemma RealPlaceSizes.card_freeIndex_complexData_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex ≤ ρ := by
  have k_le_r : 𝔰.k ≤ 𝔰.r := by
    simp only [Shape.r, card_sum]
    lia
  have card_le_r : card hF.complexData.FreeIndex ≤ 8 * 𝔰.r := by
    linarith [hF.card_freeIndex_complexData, hF.k_eq]
  exact le_trans (mod_cast card_le_r) hF.eight_mul_r_le_rho

/-- Assume the numerical hypotheses `hF`. Let `e = orthonormalPart` embed the span `X'` of the free
orthonormal basis vectors (`FreeIndex`) of the place datum `complexData` at `ℂ` into the space. Let
`x` and `y` be in `G₁`, and let `v` be a matrix whose number of rows is at most `𝔰.n`. Then there is
a matrix `C` of rank at most `3 * 𝔰.n` such that every `w` in `X'` with `C w = 0` has `v w = 0`.
Such a `w` also has `J₁ g e w = g e w` for `g = x⁻¹` and `g = (x y)⁻¹`. -/
lemma RealPlaceSizes.exists_rank_le_and_fixed_of_mulVec_eq_zero (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) :
    ∃ C : Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
      C.rank ≤ 3 * 𝔰.n ∧
      ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
        v *ᵥ w = 0 ∧
        ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
          𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
            g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w := by
  -- The `n` rows of `N` cut out the space on which `J₁` is the identity.
  let N : Matrix (Fin 𝔰.ϱ ⊕ Unit) 𝔰.BesselIndex ℂ :=
    (1 - 𝔰.J₁).submatrix (Sum.map id (inl ∘ inr)) id
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have hN (u : 𝔰.BesselIndex → ℂ) (hu : N *ᵥ u = 0) : 𝔰.J₁ *ᵥ u = u := by
    refine J₁_mulVec_eq_self_of_apply_eq (fun a ↦ ?_) ?_
    · simpa [N, mulVec_eq_sum, splitGram, Matrix.one_apply, ← sub_eq_add_neg, sub_eq_zero]
        using congrFun hu (inl a)
    · simpa [N, mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply] using congrFun hu (inr ())
  refine ⟨fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e)), ?_,
    fun w hw ↦ ?_⟩
  · grw [rank_le_card_height]
    simp only [card_sum, card_fin, card_unit]
    lia
  · obtain ⟨hv, hx, hxy⟩ : v *ᵥ w = 0 ∧ N *ᵥ x⁻¹.val.val *ᵥ e *ᵥ w = 0 ∧
        N *ᵥ (x * y)⁻¹.val.val *ᵥ e *ᵥ w = 0 := by
      simpa only [fromRows_mulVec, ← mulVec_mulVec, funext_iff, Sum.forall, elim_inl, elim_inr,
        Pi.zero_apply] using hw
    refine ⟨hv, ?_⟩
    rintro g (rfl | rfl)
    exacts [hN _ hx, hN _ hxy]

/-- Let `L ≥ ρ`, and let `S` be the size in which size `j` means modulus at most `L ^ j`. Let
`W = commonVectors x y v` be the set of the `w` with `v w = 0` and `|x⁻¹ w|² + |(x y)⁻¹ w|² < 1`.
Then some measurable `φ` is a common bound for `W` with constant `L²`: `φ u` bounds the inverse area
of `⟨u, W⟩` and the area of the numbers `c` with `⟨c u, W⟩` inside `productDifferences`, a subset of
the unit disc, and the integral of `φ ^ volumeExponent` over the vectors of size `j` is at most
`(L²) ^ (99 n (j + 1))`. -/
lemma RealPlaceSizes.exists_isCommonBound (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L)
    {S : Size (𝔰.middleGram (1 : ℂ))} (hS : ∀ j : ℕ, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ) :
    ∃ φ : (hF.complexData.FreeIndex → ℂ) → ℝ≥0∞, hF.complexData.IsCommonBound S
      (ENNReal.ofReal L ^ 2) (hF.complexData.commonVectors x y v) φ := by
  -- At most `3 n` linear conditions on `w` give `v w = 0` and put `x⁻¹ w` and `(x y)⁻¹ w` into the
  -- space on which `J₁` is the identity; the columns of `O` are orthonormal solutions, and
  -- `φ u = 36 / |Oᴴ u|²`.
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  obtain ⟨C, rank_le, hC⟩ :
      ∃ C : Matrix (Fin 𝔰.ϱ ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
        C.rank ≤ 3 * 𝔰.n ∧ ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
          v *ᵥ w = 0 ∧ ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
            𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w = g.val.val *ᵥ e *ᵥ w :=
    hF.exists_rank_le_and_fixed_of_mulVec_eq_zero x y v (by simp)
  have exponent_eq : hF.complexData.volumeExponent = s := by
    rw [PlaceData.volumeExponent, hF.card_freeIndex_complexData]
    lia
  obtain ⟨D, O, hCO, hO, h_int⟩ :
      ∃ (D : Finset hF.complexData.FreeIndex) (O : Matrix hF.complexData.FreeIndex D ℂ),
        C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j : ℕ,
          ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
              (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
            (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) :=
    exists_orthonormal_ker_lintegral_le C hF.card_freeIndex_complexData (hF.four_le.trans hρ)
      rank_le (hF.card_freeIndex_complexData_le.trans hρ)
  have h_ker (t : D → ℂ) : C *ᵥ O *ᵥ t = 0 := by rw [mulVec_mulVec, hCO, zero_mulVec]
  have hv : v * O = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun t ↦ ?_
    rw [← mulVec_mulVec, (hC _ (h_ker t)).1, zero_mulVec]
  have h_fix (g : 𝔰.G₁) (hg : g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁)) (t : D → ℂ) :
      𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ O *ᵥ t = g.val.val *ᵥ e *ᵥ O *ᵥ t :=
    (hC _ (h_ker t)).2 g hg
  let q (u : hF.complexData.FreeIndex → ℂ) : ℝ := ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖
  have h_disc (u : hF.complexData.FreeIndex → ℂ) (hu : 0 < q u) : closedBall 0 (√(q u) / 2) ⊆
      (fun w ↦ star u ⬝ᵥ w) '' hF.complexData.commonVectors x y v := by
    rw [← abs_of_nonneg (sqrt_nonneg (q u))]
    exact hF.closedBall_subset_image_commonVectors hO hv h_fix rfl (norm_pos_iff.1 hu)
  refine ⟨fun u ↦ (ENNReal.ofReal (q u / 36))⁻¹,
    { measurable := by fun_prop
      inv_volume_le u := ?_
      volume_le u := ?_
      lintegral_le j := by
        simpa only [vecsOfSize, hS, mem_ofPred_eq, exponent_eq] using h_int j }⟩
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    · exact inv_volume_le_of_closedBall_subset h_pos (h_disc u h_pos)
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    refine volume_le_of_subset_closedBall h_pos fun c hc ↦ ?_
    -- Test `c` on a common vector `w` whose product with `u` is `√(q u) / 2`.
    obtain ⟨w, hw, hw_eq⟩ :
        ∃ w ∈ hF.complexData.commonVectors x y v, star u ⬝ᵥ w = √(q u) / 2 :=
      h_disc u h_pos (by simp [abs_of_nonneg])
    have h_test : ‖c‖ * (√(q u) / 2) ≤ 1 := by
      simpa [hw_eq, abs_of_nonneg] using hF.norm_le_of_mem_productDifferences (hc w hw)
    rw [mem_closedBall_zero_iff, le_div_iff₀ (sqrt_pos.2 h_pos)]
    linarith

/-- A vector of `𝔰.BesselIndex → ℂ` with entries of modulus at most `R` has squared Euclidean length
at most `r R²`, where `r` is the rank. -/
lemma norm_toLp_sq_le {R : ℝ} {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ R) :
    ‖toLp 2 ω‖ ^ 2 ≤ 𝔰.r * R ^ 2 := by
  calc ‖toLp 2 ω‖ ^ 2 = ∑ k : 𝔰.BesselIndex, ‖ω k‖ ^ 2 := norm_sq_eq _
    _ ≤ ∑ _k : 𝔰.BesselIndex, R ^ 2 := by
        gcongr with k
        exact hω k
    _ = 𝔰.r * R ^ 2 := by simp

/-- Assume the numerical hypotheses `hF` and `ρ ≤ L`. Take two vectors `ω₁`, `ω₂` indexed by
`𝔰.BesselIndex` whose entries have modulus at most `L ^ i`. Dividing both by `L ^ (i + 2)` gives a
pair in `closePairs` of the place datum `complexData` at ℂ. -/
lemma RealPlaceSizes.smul_mem_closePairs (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {i : ℕ}
    {ω₁ ω₂ : 𝔰.BesselIndex → ℂ}
    (h₁ : ∀ k : 𝔰.BesselIndex, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k : 𝔰.BesselIndex, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ hF.complexData.closePairs := by
  have h4 : 4 ≤ L := hF.four_le.trans hρ
  have hr : 8 * 𝔰.r ≤ L := hF.eight_mul_r_le_rho.trans hρ
  have entry_le {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ L ^ i)
      (k : 𝔰.BesselIndex) : ‖(((L : ℂ) ^ (i + 2))⁻¹ • ω) k‖ ≤ (L ^ 2)⁻¹ := by
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg (by linarith)]
    grw [hω k]
    field_simp
    rw [pow_add]
  change ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₁)‖ ^ 2 + ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₂)‖ ^ 2 < 1
  calc _ ≤ 𝔰.r * (L ^ 2)⁻¹ ^ 2 + 𝔰.r * (L ^ 2)⁻¹ ^ 2 :=
        add_le_add (norm_toLp_sq_le (entry_le h₁)) (norm_toLp_sq_le (entry_le h₂))
    _ = 2 * 𝔰.r / L ^ 4 := by ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ (a := L) (by linarith) four_ne_zero]

/-- The gauge of scale `L ≥ ρ` for the place datum at `ℂ`: a number has size `j` if its modulus is
at most `L ^ j`, and the constant whose powers bound moduli and volumes is the field `loss`, equal
to `L²`. -/
def RealPlaceSizes.gauge (hρ : ρ ≤ L := by rfl) : Gauge hF.complexData := by
  obtain ⟨hk, hr, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.four_le.trans hρ
  refine
    { ofSize j := {x | ‖x‖ ≤ L ^ j}
      loss := .ofReal L ^ 2
      mul_mem_ofSize hx hy := (norm_mul_le_of_le hx hy).trans_eq (pow_add ..).symm
      sum_mem_ofSize := fun h_card hf ↦ ?sum
      neg_mem_iff_and_star_mem_iff := by simp
      zero_one_mem_ofSize i :=
        ⟨by simpa using by positivity, by simpa using one_le_pow₀ (by linarith)⟩
      splitGram_and_inv_mem := by
              simp [inv_eq_left_inv IsHermitianInvolution.mul_self, h4.trans',
                (entry_norm_bound_of_unitary IsHermitianInvolution.mem_unitary ..).trans]
      isCompact_ofSize _ := by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _
      two_le_loss := ?le
      loss_ne_top := by simp
      pairs_le := by simp
      one_le_kernelBound := by simpa [abs_of_pos pi_pos] using by linarith [two_le_pi]
      levelUnit_mem_ofSize := by simpa using by linarith
      hasMatrixSize_basisMatrix := ?basis
      traceOne_div_mem_ofSize := ?trace
      hasMatrixSize_boxSet := by
              simp +contextual [HasMatrixSize, (norm_apply_le_l2_opNorm ..).trans, hρ.trans']
      mem_vecsOfSize_of_mem_closePairs := fun ω₁ ω₂ h_close ↦ ?close
      exists_unit_smul_mem_closePairs i _ :=
        ⟨(Units.mk0 ((L : ℂ) ^ (i + 2)) (by simpa using by linarith))⁻¹,
          by simp [abs_of_nonneg, h4.trans'],
          fun _ h₁ _ h₂ ↦ hF.smul_mem_closePairs hρ h₁ h₂⟩
      modulus_le := ?md
      volume_ofSize_le := ?vol
      two_mul_blockRank_le := by simp [hk, PlaceData.blockRank]
      exists_blockKernel := ?block
      exists_commonBound x _ y _ := hF.exists_isCommonBound hρ (fun _ ↦ rfl) x y }
  case block =>
    -- the spheres of ℂ² have mass at most `4 π² L ^ (2 j)` in size `j`
    obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
      exists_isDisintegration_le_sphereDensity (κ := Fin 2) (by simp)
    refine ⟨l, h_finite, h_dis, fun β j ↦ (h_mass β (L ^ j)).trans ?_⟩
    have h_one : 1 ≤ L ^ j := one_le_pow₀ (by linarith)
    have h_sphere : sphereDensity 2 (2 * (L ^ j) ^ 2) ≤ (L ^ 2) ^ (2 * (j + 1)) :=
      calc sphereDensity 2 (2 * (L ^ j) ^ 2) = 4 * π ^ 2 * (L ^ j) ^ 2 := by
            simp only [sphereDensity]
            norm_num
            ring
        _ ≤ L ^ 2 * L ^ 2 * (L ^ j) ^ 4 := by
            gcongr
            exacts [by nlinarith, pi_le_four.trans h4, by norm_num]
        _ = (L ^ 2) ^ (2 * (j + 1)) := by ring
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h_sphere)
  case sum =>
    rify at h_card
    simp_all [pow_succ']
    grw [norm_sum_le, hf]
    simp
    bound
  case le =>
    simp (disch := positivity)
    bound [sq_nonneg (L - 1)]
  case basis =>
    simp [HasMatrixSize, apply_ite, complexBasis, Pi.single_apply, Matrix.one_apply]
    grind [norm_add_le, norm_one, norm_I]
  case trace =>
    simp
    linarith
  case close =>
    have h_entry (k : 𝔰.BesselIndex) : ‖ω₁ k‖ ≤ 1 ∧ ‖ω₂ k‖ ≤ 1 :=
      norm_apply_le_one_of_sq_add_sq_lt_one h_close k
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa using (h_entry k).1.trans (by linarith)
    · simpa using (norm_sub_le_of_le (h_entry k).1 (h_entry k).2).trans (by linarith)
  case md =>
    simp (disch := positivity) [← ofReal_norm, pow_right_comm]
    bound
  case vol =>
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]
    ring_nf
    bound

/-! ### Lengths and the depth at the complex place -/

/-- The length of the vector y at the point g: the Euclidean length of g⁻¹ y. -/
def lengthAt (g : 𝔰.G₁) (y : 𝔰.BesselIndex → ℂ) : ℝ := ‖toLp 2 (g⁻¹.val.val *ᵥ y)‖

section Depth

variable {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {l : ℕ} {y : 𝔰.BesselIndex → ℂ} {t : ℝ}

lemma lengthAt_nonneg : 0 ≤ lengthAt g y := norm_nonneg _

lemma lengthAt_smul (c : ℂ) : lengthAt g (c • y) = ‖c‖ * lengthAt g y := by
  simp [lengthAt, norm_smul, mulVec_smul]

/-- At ℂ a number c lies in `stableProducts a x y` exactly if c = ⟨e_a, ω⟩ for a vector ω orthogonal
to the e_b, b < a, whose class modulo these e_b has a lift ω' with |ω|_x² + |ω'|_{x y}² < 1. -/
lemma RealPlaceSizes.mem_stableProducts_iff (hF : RealPlaceSizes 𝔰 ρ s b) {a : Fin 𝔰.ϱ} {x y : 𝔰.G₁}
    {c : ℂ} :
    c ∈ hF.complexData.stableProducts a x y ↔
      ∃ ω ω' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ω ∧ ω (eStar a) = c ∧ CongrBelow a ω ω' ∧
        lengthAt x ω ^ 2 + lengthAt (x * y) ω' ^ 2 < 1 := by
  simp only [PlaceData.stableProducts, PlaceData.IsStable, complexData_closePairs, lengthAt,
    mem_image,
    mem_ofPred_eq]
  tauto

end Depth

end New.Floors

end RealPlaceGauge

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealShells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- `F` is the cut of the normalised Bessel function `F₀` of irreducible type `rep`: the two form a
cut pair (`New.IsCutPair`) with base `b` and decay rate `f`, and the box radius `ρ`, the exponent
`s` and `b` satisfy the numerical hypotheses `New.Floors.RealPlaceSizes`. -/
structure IsCutBessel (F : C(𝔰.G₁, EuclideanSpace ℂ I))
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ) (ρ : ℝ) (s : ℕ) (b : ℝ)
    (F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)) (f : ℕ) : Prop extends
    IsCutPair b f rep (FullOrCut.select F₀ F), RealPlaceSizes 𝔰 ρ s b where
  /-- Every matrix that commutes with all `rep h` is scalar. -/
  irreducible (M : Matrix I I ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
      M ∈ Set.range (Matrix.scalar I)

namespace IsCutBessel

/-- The normalising constant vol U(k) / vol U(r) / (λ · card I)² of the forms, where k = card κ, r
is the rank of the group and λ = `New.Floors.RealPlaceSizes.haarRatio` is the ratio of the two Haar
measures. -/
def formConst (hF : IsCutBessel F rep ρ s b F₀ f) : ℝ :=
  volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

section

/-- A cut Bessel function `F` is cut for the place datum at ℂ: it is a Bessel function of frequency
`1` and vanishes off the translates of the box `‖x‖ ≤ ρ` by the Bessel unipotent group. -/
lemma isCut_complexData (hF : IsCutBessel F rep ρ s b F₀ f) : hF.complexData.IsCut F := by
  have h_bes : IsBesselFunction rep F := hF.isBesselFunction .cut
  refine ⟨⟨h_bes.toIsBoundedMeasurable, by simpa using h_bes.map_unipotent_mul⟩,
    fun {x} hx ↦ ?_⟩
  have h_size : besselLength x ≤ ρ := hF.rho_eq.ge.trans' (hF.inCut_of_ne_zero x hx)
  exact RealPlace.exists_norm_le_of_besselLength_le h_size

/-- For the gauge of size `L`, a number has size `i` if its modulus is at most `L ^ i`. -/
lemma mem_ofSize_gauge (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) {i : ℕ} {z : ℂ} :
    z ∈ (hF.gauge hL).ofSize i ↔ ‖z‖ ≤ L ^ i :=
  Iff.rfl

/-- For the gauge of size `L`, the list `p` is a head of length `j` if the products of its first
`l ≤ j` entries have inverse modulus at most `L`. -/
lemma isHead_gauge_iff (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) :
    (hF.gauge hL).IsHead j p ↔ ∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L := by
  simp only [IsHead, hF.mem_ofSize_gauge, Units.val_inv_eq_inv_val, norm_inv, pow_one]

end

/-- If `1 ≤ L` and `L ^ K ≤ B`, then `max L x ^ K ≤ B * max 1 x ^ K`: replacing `L` by `max L x`
costs at most the factor `max 1 x ^ K`. -/
lemma max_pow_le_mul_max_one_pow {K : ℕ} {L B x : ℝ} (hB : L ^ K ≤ B) (hL : 1 ≤ L) :
    max L x ^ K ≤ B * max 1 x ^ K := by
  have h_max : max L x ≤ L * max 1 x :=
    max_le (le_mul_of_one_le_right (by positivity) (le_max_left 1 x))
      ((le_max_right 1 x).trans (le_mul_of_one_le_left (by positivity) hL))
  grw [h_max, mul_pow, hB]

/-- If the product δ of the first `j + 1` entries of `p` has modulus at most `R`, the weight
`New.headWeight` gains the factor `max 1 ‖δ‖⁻¹ ^ K` from length `j` to length `j + 1`. -/
lemma headWeight_succ_of_le {R : ℝ} (K : ℕ) (h_le : ‖(∏ a ∈ range (j + 1), p a).val‖ ≤ R) :
    headWeight R K (j + 1) p =
      headWeight R K j p * max 1 ‖(∏ a ∈ range (j + 1), p a).val‖⁻¹ ^ K := by
  rw [Units.coe_prod] at h_le ⊢
  rw [headWeight, prod_range_succ, ite_eq_left h_le, headWeight]

/-- For a cut Bessel function `F` of box radius ρ and lists p, q there is L ≥ ρ such that (a) p and
q are heads of length j for the gauge of size L: the products of their first l terms, l ≤ j, have
inverse modulus at most L; (b) L ^ K ≤ ρ ^ K times the weights `New.headWeight` R K j of p and q,
for every R that bounds the moduli of these products. -/
lemma exists_gauge_isHead (hF : IsCutBessel F rep ρ s b F₀ f) (j : ℕ) (p q : ℕ → ℂˣ) (K : ℕ) :
    ∃ L : ℝ, ∃ hL : ρ ≤ L,
      (hF.gauge hL).IsHead j p ∧
      (hF.gauge hL).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ K ≤ ρ ^ K * (headWeight R K j p * headWeight R K j q) := by
  -- Induction on `j`: `L` is the largest of `ρ` and the inverse norms of the partial products.
  -- Each step enlarges `L` once for `p` and once for `q` (`max_pow_le_mul_max_one_pow`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  simp only [hF.isHead_gauge_iff, exists_prop]
  induction j with
  | zero => exact ⟨ρ, le_rfl, by simpa, by simpa, fun R _ ↦ by simp [headWeight]⟩
  | succ j ih =>
    obtain ⟨L, hL, head_p, head_q, h_weight⟩ := ih
    let x : ℂˣ := ∏ a ∈ range (j + 1), p a
    let y : ℂˣ := ∏ a ∈ range (j + 1), q a
    let L' : ℝ := max (max L ‖x.val‖⁻¹) ‖y.val‖⁻¹
    have L_le : L ≤ L' := le_max_of_le_left (le_max_left ..)
    have head_p' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L' := by grind
    have head_q' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, q a).val‖⁻¹ ≤ L' := by grind
    refine ⟨L', hL.trans L_le, head_p', head_q', fun R h_le ↦ ?_⟩
    have ⟨hx, hy⟩ : ‖x.val‖ ≤ R ∧ ‖y.val‖ ≤ R := h_le (j + 1) le_rfl
    have one_le_L : 1 ≤ L := one_le_ρ.trans hL
    let B : ℝ := ρ ^ K * (headWeight R K j p * headWeight R K j q)
    have step_x : max L ‖x.val‖⁻¹ ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K :=
      max_pow_le_mul_max_one_pow (h_weight R fun l hl ↦ h_le l (by lia)) one_le_L
    calc L' ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K * max 1 ‖y.val‖⁻¹ ^ K :=
          max_pow_le_mul_max_one_pow step_x (le_max_of_le_left one_le_L)
      _ = ρ ^ K * (headWeight R K (j + 1) p * headWeight R K (j + 1) q) := by
        rw [headWeight_succ_of_le K hx, headWeight_succ_of_le K hy]
        ring

/-! ### Support of the forms -/

/-! ### Deep vectors and dyadic shells -/

/-! ### Summation over the shells -/

end IsCutBessel

end ComplexShells

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealBandLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

variable (F) in
/-- The vector Ξ(p): the tensor J(w_p σ_p) times the real normalising factor of
`New.normalizedOrbitalIntegral`. Here J(γ) = ∫ F(y) ⊗ F(γ⁻¹y)^* dy, w_p is the Weyl element
`weylElem ϱ p`, and σ_p is the chart `New.Floors.cellChart` of floor ϱ at the last entry `p ϱ`. -/
noncomputable def normalizedCellIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  normalizedOrbitalIntegral (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

/-- The vector Ξ(p) = `normalizedCellIntegral F p` of a cut Bessel function `F` is continuous in the
list `p` of units. -/
lemma IsCutBessel.continuous_normalizedCellIntegral (hF : IsCutBessel F rep ρ s b W f) :
    Continuous (normalizedCellIntegral F) := by
  -- Near `p` all `c` are heads for one gauge `Γ`, so the integrand of `besselOrbitalIntegral` is
  -- supported in a fixed compact set, and it is jointly continuous.
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨L, hL, hp, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p p 0
  let Γ : Gauge hF.complexData := hF.gauge (le_add_of_le_of_nonneg hL zero_le_one)
  have boost_cont : Continuous fun c : (ℕ → ℂˣ) × 𝔰.G₁ ↦ cellChart 𝔰 𝔰.ϱ (c.1 𝔰.ϱ) := by
    -- At a nonzero entry of the top floor, `cellChart` is given by the formula for the boost.
    have chart_eq (c : ℂˣ) : cellChart 𝔰 𝔰.ϱ c =
        cellBoost 𝔰 (c / (min 1 ‖(c : ℂ)‖ : ℝ)) (one_le_norm_div_min c.ne_zero) :=
      dite_eq_left ⟨rfl, c.ne_zero⟩
    simp only [continuous_U_iff_matrix, chart_eq]
    fun_prop (disch := simp [ne_of_gt])
  -- The inverse partial products of `p` have norm at most L < L + 1, the size of `Γ`.
  have heads : ∀ᶠ c in nhds p, Γ.IsHead 𝔰.ϱ c := by
    refine (Set.finite_Iic 𝔰.ϱ).eventually_all.2 fun i hi ↦ ?_
    have norm_cont : ContinuousAt (fun c : ℕ → ℂˣ ↦ ‖((∏ a ∈ range i, c a)⁻¹ : ℂˣ).val‖) p := by
      fun_prop
    have p_lt : ‖((∏ a ∈ range i, p a)⁻¹ : ℂˣ).val‖ < (L + 1) ^ 1 := (hp i hi).trans_lt (by simp)
    exact norm_cont.eventually_le_const p_lt
  have J_cont :
      ContinuousOn (fun c ↦ besselOrbitalIntegral volume F
        (weylElem 𝔰.ϱ c * cellChart 𝔰 𝔰.ϱ (c 𝔰.ϱ)))
        {c | Γ.IsHead 𝔰.ϱ c} := by
    refine (PiLp.continuous_toLp ..).comp_continuousOn (continuousOn_pi.2 fun i ↦
      continuousOn_integral_of_compact_support (Γ.isCompact_hasMatrixSize (j := 60 * 𝔰.n ^ 2))
        (by fun_prop) fun c y hc y_large ↦ ?_)
    -- Off the compact set one of the two values of `F` in the integrand is zero.
    have h_zero : F y = 0 ∨ F ((weylElem 𝔰.ϱ c * cellChart 𝔰 𝔰.ϱ (c 𝔰.ϱ))⁻¹ * y) = 0 := by
      by_contra! ⟨hy, hy'⟩
      exact y_large
        (Γ.hasMatrixSize_of_ne_zero hF.isCut_complexData hc cellChart_mem_floorGroup hy hy')
    rcases h_zero with h | h <;> rw [h] <;> simp
  -- `normalizedCellIntegral` is `besselOrbitalIntegral` times a continuous real factor.
  exact .smul (M := ℝ) (by fun_prop) (J_cont.continuousAt heads)

/-- The compact group U(κ), embedded in G₁ by `embedH`, acts on the values of a cut Bessel function
by unitary maps, so left translation by it keeps the inner products of these values. -/
lemma IsCutBessel.inner_embedH_mul (hF : IsCutBessel F rep ρ s b W f)
    (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x y : 𝔰.G₁) :
    ⟪F (embedH k * x), F (embedH k * y)⟫_ℂ = ⟪F x, F y⟫_ℂ := by
  simp [(hF.isBesselFunction .cut).map_unitary_mul, Unitary.map_mem,
    ContinuousLinearMap.inner_map_map_of_mem_unitary]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `F` be a cut Bessel function and let `p`, `q` have the same entry at index `ϱ`, `q ϱ = p ϱ`.
Let `σ` fix the hyperbolic basis vectors of floor below `ϱ`, with h(z, σ
z) = `realFrameGram σ 𝔰.top 𝔰.top` equal to `p ϱ`. Then the inner product of
`normalizedCellIntegral F p` and `normalizedCellIntegral F q` equals that of
`normalizedOrbitalIntegral σ F p` and `normalizedOrbitalIntegral σ F q`. -/
lemma IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    {p q : ℕ → ℂˣ} (hp : realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (hq : q 𝔰.ϱ = p 𝔰.ϱ) :
    ⟪normalizedCellIntegral F p, normalizedCellIntegral F q⟫_ℂ =
      ⟪normalizedOrbitalIntegral σ F p, normalizedOrbitalIntegral σ F q⟫_ℂ := by
  by_cases! norm_p : ‖(p 𝔰.ϱ).val‖ ≤ 1
  · -- The normalising factor √(‖p ϱ‖ ^ 2 - 1) vanishes on both sides.
    simp [normalizedCellIntegral, norm_p, hF.k_eq, normalizedOrbitalIntegral, sqrt_eq_zero']
  obtain ⟨L, hL, head_p, head_q, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  obtain ⟨k, k', rfl⟩ : ∃ k k' : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      σ = embedH k * cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ) * embedH k' :=
    cartan_decomposition hσ hp norm_p
  -- Both sides have the same normalising factors and are double integrals.
  simp only [normalizedCellIntegral, normalizedOrbitalIntegral, hq, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, hσ, cellChart_mem_floorGroup,
    inner_besselOrbitalIntegral _ hF.isCut_complexData F.continuous_toFun head_p head_q]
  congr 2
  -- On the right-hand side, multiply both variables on the left by `k`, which commutes with the
  -- Weyl elements.
  have translate (r : ℕ → ℂˣ) (τ y : 𝔰.G₁) :
      (weylElem 𝔰.ϱ r * (embedH k * τ * embedH k'))⁻¹ * (embedH k * y) =
        embedH k'⁻¹ * ((weylElem 𝔰.ϱ r * τ)⁻¹ * y) := by
    simp [mul_assoc, weylElem_mul_left_comm, embedH_mem_floorGroup]
  nth_rw 2 [← integral_mul_left_eq_self _ (embedH k, embedH k)]
  simp only [Prod.fst_mul, Prod.snd_mul, translate, hF.inner_embedH_mul]

/-!
## The mass on the bottom floor, decay, and the local bounds
-/

end BandLimits

end New.Floors

end
end GRHReadable
end


