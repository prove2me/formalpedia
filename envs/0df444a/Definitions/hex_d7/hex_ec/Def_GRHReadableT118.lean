-- Prove2me | Definitions.hex_d7.hex_ec.Def_GRHReadableT118
-- name    : GRHReadableT118
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:31.125824+00:00
-- url     : https://prove2.me/theorems/d7ec2be2-5c42-501a-bea7-f0fd6425a494
-- title:
--   Definitions bundle GRHReadableT118 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 129 declarations of that development: 19 definitions, 5 inductive types or structures and 105 theorems. The definitions and types are `GRHReadable.New.IsMatchingLevel`, `GRHReadable.New.Variety.DefiniteClass.orbit`, `GRHReadable.New.Variety.IsCoefficientSystem`, `GRHReadable.New.Variety.IsNullHecke`, `GRHReadable.New.Variety.IsSafeGoodPEL`, `GRHReadable.New.Variety.IsTestEigenform`, `GRHReadable.New.Variety.IsTestVector`, `GRHReadable.New.Variety.OccursInWeight`, `GRHReadable.New.Variety.blockOf`, `GRHReadable.New.Variety.blockPoint`, `GRHReadable.New.Variety.definiteTerm`, `GRHReadable.New.Variety.extendedEmbedding`, `GRHReadable.New.Variety.localAut`, `GRHReadable.New.Variety.markedTerm`, `GRHReadable.New.Variety.markedTriple`, `GRHReadable.New.Variety.reflectionSigns`, `GRHReadable.New.Variety.splittingIdempotent`, `GRHReadable.New.Variety.splittingPoly`, `GRHReadable.New.Variety.splittingRadical`, `GRHReadable.New.Variety.strictlyDominantAt`, `GRHReadable.New.Variety.tauHecke`, `GRHReadable.New.Variety.tripleBlock`, `GRHReadable.New.Variety.twistedWeylMatrix`, `GRHReadable.New.Variety.twistedWeylRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.DiscreteSeries.Character.WeylCharacterFormula`, `Lib.GaloisRep.BaseChange.CongruenceLevelMatching`, `Lib.GaloisRep.BaseChange.GlobalRoot`, `Lib.GaloisRep.Main.CuspidalTypes`, `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.PELDataExistence`, `Lib.Shimura.TraceFormula.DefiniteTrace`, `Lib.Shimura.TraceFormula.MarkedDefiniteSums`, `Lib.Shimura.TraceFormula.TestFunction`, `Lib.Shimura.Transfer.Lefschetz`, `Lib.Shimura.Transfer.MarkedPairs`, `Lib.Shimura.Transfer.WeightOccurs`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT095`, `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100` and `GRHReadableT101` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT140` and `GRHReadableT141`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097
import Definitions.hex_3e.hex_5d.Def_GRHReadableT098
import Definitions.hex_a9.hex_d0.Def_GRHReadableT099
import Definitions.hex_ca.hex_b9.Def_GRHReadableT100
import Definitions.hex_ad.hex_34.Def_GRHReadableT101

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

theorem inner_eq_petersson (y y' : V.Form e) : ⟪y, y'⟫_ℂ = V.petersson y y' := rfl

/-! ### Forms of type `e` -/

end New.Space

end Petersson

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.WeylCharacterFormula
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

section WeylTrace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

namespace New.Variety

variable {a : ℕ} {ι : Type} [Fintype ι]

/-- If the `r i` are nonzero, a common integer shift `d` of the exponents comes out of
`det (r i ^ (d + k j))` as the factor `(∏ r i) ^ d`. -/
lemma det_zpow_add {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0) (d : ℤ) (k : Fin a → ℤ) :
    (of fun i j : Fin a ↦ r i ^ (d + k j)).det =
      univ.prod r ^ d * (of fun i j : Fin a ↦ r i ^ k j).det := by
  -- Row `i` has the factor `r i ^ d`.
  simp only [zpow_add₀ (h_ne _), ← prod_zpow]
  exact det_mul_column _ _

/-- Weyl's character formula: if each g_v in GL_a(ℂ) has distinct eigenvalues x_{v,i}, the trace of
`New.weylRep κ e` (the Schur module of κ twisted by the powers e_v of the determinants) at g times
∏_v det(x_{v,i}^j) equals ∏_v det(x_{v,i}^(e_v + λ_{v,a−1−j} + j)), with 0 ≤ i, j < a, λ_{v,k} the
sum of the κ v h for k < h < a (`rankAt fun _ ↦ Fin a` gives every block the size a), and λ the
weight `New.diagramWeight` of κ.

Known result: Weyl's character formula for GL_a. -/
lemma trace_weylRep [DecidableEq ι] (κ : ι → ℕ → ℕ) (e : ι → ℤ) {g : ι → GL (Fin a) ℂ}
    {x : ι → Fin a ↪ ℂ} (hg : ∀ (v : ι) (i : Fin a), (g v).val.charpoly.IsRoot (x v i)) :
    (weylRep κ e g).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (e v + ↑(diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j))).det := by
  -- diagonalise each `g v`; the trace is invariant under conjugation
  have h_eigen (v : ι) : ∃ h : GL (Fin a) ℂ, h.1 * diagonal (x v) = (g v).1 * h.1 :=
    isConj_diagonal_of_isRoot_charpoly (hg v)
  choose h h_diag using h_eigen
  have h_trace : (weylRep κ e g).trace =
      (∏ v : ι, (univ.prod (x v)) ^ e v) * (schur κ fun v ↦ diagonal (x v)).trace := by
    have h_conj (v : ι) : ((h⁻¹ * (g * h)) v).1 = diagonal (x v) := by simp [← h_diag]
    rw [← mul_inv_cancel_right g h, map_mul, trace_mul_comm, ← map_mul]
    generalize h⁻¹ * (g * h) = g' at h_conj ⊢
    simp [weylRep, Units.smul_def, h_conj]
  -- the formula for diagonal matrices, and the shift by `e v` in each determinant
  have h_diagonal : (schur κ fun v : ι ↦ diagonal (x v)).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j)).det :=
    weyl_character (fun _ : ι ↦ Equiv.refl (Fin a)) _
  rw [h_trace, mul_assoc, h_diagonal, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [det_zpow_add fun i ↦
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (hg v i))]
  norm_cast

end New.Variety

end WeylTrace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

section NeatLevel

open _root_.NumberField _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Rat _root_.GRHReadable.RingHom _root_.RingHom _root_.Module _root_.Matrix.Module _root_.Algebra _root_.Ideal.Algebra

namespace New.Variety

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

/-! ### Uniqueness of the form, and automorphisms -/

/-- Let `(x, ℓ, β)` be a signed frame, let `y ∈ GL_n(E)` fix `ℓ` under `ratConj`, and let
`(x⁻¹ y x)⁻¹` be a frame for the identity form (so `y` is an automorphism of the object given by
`x`). If `x⁻¹ y x` is congruent to `1` modulo an ideal `J` of `Ô E`, and `J` meets `𝓞 E`
inside an ideal `I` of norm above `(2 * card n) ^ [E : ℚ]`, then `y = 1`. -/
lemma IsSignedFrameFor.eq_one_of_congr_large_norm (h : IsSignedFrameFor x ℓ β) {I : Ideal (𝓞 E)}
    (J : Ideal (Ô E)) (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ 1)
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hℓ : ratConj y ℓ = ℓ) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (hJI : under (𝓞 E) J ≤ I) :
    y = 1 := by
  -- The eigenvalues of `y` have modulus `1`, so the conjugates of `tr y - n` have modulus at most
  -- `2 * n`. This number lies in `I`, so its norm is a multiple of `absNorm I` and smaller, hence
  -- `0`. An isometry of a positive form whose trace is `n` is the identity.
  obtain ⟨h_form, h_root⟩ := h.similitude_and_root_norm h_frame hℓ
  obtain ⟨-, h_pos_all⟩ := h
  have h_conj_le (v : InfinitePlace E) : ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n :=
    norm_trace_sub_one_le_of_mul_star_eq_one v fun r hr ↦ by exact_mod_cast h_root v r hr
  have h_trace : y.val.trace = card n :=
    trace_eq_card_of_mem_congruenceGL h_cong hJI h_large h_conj_le
  have h_isom : y.valᴴ * β * y.val = β := by simpa using h_form
  obtain ⟨w, hw⟩ := exists_ne (v₀ : InfinitePlace E)
  have h_pos : (β.map (Φ w)).PosDef := by simpa [hw] using h_pos_all w
  exact eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq w h_pos h_isom h_trace

/-! ### Neat levels and freeness -/

/-- Let `E` have a base place (`CMBase`, so at least two infinite places) and let `n` be nonempty.
For all but finitely many finite places `w` of `E`, every nonzero `𝔑 : 𝓞 E` that lies in `w` is a
neat level (`IsNeat n 𝔑`). -/
lemma eventually_isNeat :
    ∀ᶠ w : FinPlace E in Filter.cofinite, ∀ 𝔑 ≠ (0 : 𝓞 E), 𝔑 ∈ w.asIdeal → IsNeat n 𝔑 := by
  -- All but finitely many places have norm above `(2 * n) ^ [E : ℚ]`; there
  -- `IsSignedFrameFor.eq_one_of_congr_large_norm` applies.
  filter_upwards [(Northcott.finite_le (h := FinPlace.q)
    ((2 * Fintype.card n) ^ Module.finrank ℚ E)).compl_mem_cofinite] with w hw 𝔑 h𝔑 h𝔑w
  have hw_large : (2 * card n) ^ finrank ℚ E < w.q := not_le.1 hw
  refine ⟨h𝔑, fun {x ℓ y} h_signed h_level hℓ ↦ ?_⟩
  obtain ⟨β, hx⟩ := h_signed
  -- The level `𝔑` as an ideal of `Ô E`.
  let J : Ideal (Ô E) := span {algebraMap (𝓞 E) (Ô E) 𝔑}
  obtain ⟨-, h_cong_𝔑⟩ := Subgroup.mem_inf.1 h_level
  have h_algebraMap :
      algebraMap (Ô E) (𝔸f E) (algebraMap (𝓞 E) (Ô E) 𝔑) = algebraMap (𝓞 E) (𝔸f E) 𝔑 := rfl
  have h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id := by
    simpa [J, Submodule.map_span, h_algebraMap] using h_cong_𝔑
  -- An integer divisible by `𝔑` in `Ô E` is divisible by `𝔑` in `𝓞 E`, so lies in `w`.
  have hJI : under (𝓞 E) J ≤ w.asIdeal := fun a ha ↦
    mem_of_dvd _ ((dvd_iff_Ô h𝔑).1 (mem_span_singleton.1 ha)) h𝔑w
  exact hx.eq_one_of_congr_large_norm J (levelGU.isScalarFrame_inv_one h_level) h_cong hℓ hw_large
    hJI

end New.Variety

end NeatLevel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CongruenceLevelMatching
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

section UnitPairs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.GRHReadable.Set _root_.Set

/-- If `ι Y = v • (g - 1)` with `ι` injective, `ι` carries `τ` to `σ`, and `σ` fixes `v` and the
characteristic polynomial of `g`, then `τ` fixes the characteristic polynomial of `Y`. -/
lemma New.charpoly_map_eq_self_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] {ι : O →+* R} (h_inj : (⇑ι).Injective) {τ : O →+* O} {σ : R →+* R}
    (hιτ : ∀ x : O, ι (τ x) = σ (ι x)) {v : R} (hσv : σ v = v) {Y : Matrix n n O} {g : Matrix n n R}
    (hY : Y.map ι = v • (g - 1)) (hg : g.charpoly.map σ = g.charpoly) :
    Y.charpoly.map τ = Y.charpoly := by
  -- Compare coefficients after applying the injective `ι`: `ι` carries `charpoly Y` to the
  -- characteristic polynomial of `v • (g - 1)`, whose coefficients are powers of `v` times those
  -- of `charpoly (g - 1) = (charpoly g).comp (X + 1)`, and `σ` fixes all of these.
  have h_shift : (g - 1).charpoly = g.charpoly.comp (X + 1) := by
    simpa using g.charpoly_sub_scalar 1
  refine Polynomial.ext fun i ↦ h_inj ?_
  rw [coeff_map, hιτ]
  simp [← coeff_map, ← charpoly_map, hY, hσv, hg, h_shift, charpoly_smul_coeff,
    Polynomial.map_add, map_comp]

/-- Let `O` be integrally closed in `R`, and let `-C` be a matrix over `R` killed by a monic
polynomial over `O`. If `M ∣ m` in `O`, then `det (1 + m • C)` is the image of an element of `O`
that is `1` modulo `M`. -/
lemma New.exists_det_one_add_smul_eq {O R k : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Fintype k] [DecidableEq k] (h_closed : IsIntegrallyClosedIn O R) {C : Matrix k k R} {F : O[X]}
    (hF : F.Monic) (hC : aeval (-C) (F.map (algebraMap O R)) = 0) {m M : O} (hM : M ∣ m) :
    ∃ w : O, (1 + m • C).det = 1 + algebraMap O R (M * w) := by
  -- The characteristic polynomial of `-C` divides a power of `F`, so its coefficients are integral
  -- and come from `O`. Its reverse takes the value `det (1 + m • C)` at `m` and `1` at `0`.
  have h_dvd : (-C).charpoly ∣ (F ^ Fintype.card k).map (algebraMap O R) := by
    simpa [hC] using charpoly_dvd_charpoly_aeval_comp (Y := -C) (F.map (algebraMap O R))
  have h_int : (-C).charpoly.reverse ∈ lifts (algebraMap O R) := by
    refine (reverse _).lifts_iff_coeff_lifts.mpr fun i ↦ h_closed.isIntegral_iff.mp ?_
    simpa [reverse] using isIntegral_coeff_of_dvd _ _ (hF.pow _) (charpoly_monic _) h_dvd _
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp h_int
  obtain ⟨w, hw⟩ : M ∣ Q.eval m - Q.eval 0 := hM.trans (by simpa using Q.sub_dvd_eval_sub m 0)
  use w
  rw [← hw]
  simp [← eval_map_apply, hQ, eval_det, ← smul_eq_mul_diagonal, reverse_charpoly, charpolyRev]

/-- Let `ι Y = v • (g - 1)`. For a polynomial `r` over `O`, the characteristic polynomial of `r Y`
at `r (v • (B - 1))` is a multiple of the characteristic polynomial of `g` at `B`. -/
lemma New.aeval_charpoly_dvd_of_smul_sub_one {O R n k : Type} [CommRing O] [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {ι : O →+* R} {v : R} {Y : Matrix n n O}
    {g : Matrix n n R} (hY : Y.map ι = v • (g - 1)) (B : Matrix k k R) (r : O[X]) :
    aeval B g.charpoly ∣ aeval (aeval (v • (B - 1)) (r.map ι)) ((aeval Y r).charpoly.map ι) := by
  -- `charpoly g` divides `(charpoly s(g)).comp s`; evaluate at `B` and read `s(g)` as `ι (r(Y))`.
  let s : R[X] := (r.map ι).comp (v • (X - 1))
  have h_dvd : g.charpoly ∣ (aeval g s).charpoly.comp s := charpoly_dvd_charpoly_aeval_comp s
  simpa [s, ← hY, ← map_aeval_matrix, charpoly_map, aeval_comp] using aeval_dvd B h_dvd

/-- For a unitary `γ`, a hermitian `v` and `a` with `a * v * v = v`, the matrix `B = v • (γ - 1)`
satisfies `star B * (1 + a • B) = -B`. -/
lemma New.star_smul_sub_one_mul_one_add_smul_eq_neg {R n : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {a v : R} (hav : a * v * v = v) (hv_star : star v = v)
    (γ : U (1 : Matrix n n R)) :
    star (v • (γ.val.val - 1)) * (1 + a • v • (γ.val.val - 1)) = -(v • (γ.val.val - 1)) := by
  -- Expand with `γᴴ = γ⁻¹`; `match_scalars` leaves one scalar identity for each of the
  -- coefficients, which follow from `a * v * v = v` and `star v = v`.
  simp [← inv_val_eq_conjTranspose, smul_smul, mul_add, mul_sub, sub_mul, star]
  match_scalars <;> grind

/-- The two support conditions of `New.IsMatchingPair` for the indicator functions of a subgroup
`L` of `G`. Let `Nm : G → G` map `L` into itself, and let `γ ∈ L` imply `a ∈ L`. Then the
indicator of `L` takes the same value at `j x` and at `a` whenever `j x = γ = Nm a`, and
`a⁻¹ * δ ∈ L` whenever `Nm δ = γ` and `δ` lies in the support of the indicator of `L`. -/
lemma indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem {G A : Type*} [Group G] {L : Subgroup G}
    {Nm : G → G} (j : A → G) (h_norm_mem : ∀ {δ : G}, δ ∈ L → Nm δ ∈ L) {γ a : G}
    (ha_mem : γ ∈ L → a ∈ L) :
    (∀ x : A, j x = γ → Nm a = γ → (indicator L 1 ∘ j) x = indicator L (1 : G → ℂ) a) ∧
    ∀ δ : G, Nm δ = γ → indicator L (1 : G → ℂ) δ ≠ 0 → a⁻¹ * δ ∈ L := by
  classical
  constructor
  · rintro x hjx rfl
    have h_iff : Nm a ∈ L ↔ a ∈ L := ⟨ha_mem, h_norm_mem⟩
    simp [hjx, Set.indicator_apply, h_iff]
  · rintro δ rfl hδ_supp
    have hδ_mem : δ ∈ L := by simpa using hδ_supp
    exact mul_mem (inv_mem (ha_mem (h_norm_mem hδ_mem))) hδ_mem

/-- Roots for one matrix in `New.cocyclesSplit_and_isMatchingPair_of_congruence`
(`ι = algebraMap O R`). Let `O` be profinite and integrally closed in `R`. Let `τ` commute with
`star`, be tame at levels `0` and `m = star m`, fix a `c` with `c - star c` a unit, and satisfy
`ι ∘ τ = σ ∘ ι`. Let `v` be `star`- and `σ`-fixed with `ι m * v = ι u` and `ι u * v = v`. If
`ι Y = v • (g - 1)`, `1 + m • Y` is a unit and `σ` fixes the characteristic polynomial of `g`, then
there are polynomials `z`, `z'` over `O` with the following property at `B' = v • (B - 1)`, for each
root `B` of that polynomial: `1 + m z'` inverts `1 + m z`, and the twisted norm
`T = (1 + m z) ⋯ τ^{p-1}(1 + m z)` has `(1 + m • B') * star T = T` if
`star B' * (1 + m • B') = -B'`. -/
lemma New.exists_twisted_root_of_smul_sub_one {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c u : O} (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R}
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hv_star : star v = v) (hσv : σ v = v) {Y : Matrix n n O} {g : U (1 : Matrix n n R)}
    (hY : Matrix.map Y (algebraMap O R) = v • (g.val.val - 1)) (hY_unit : IsUnit (1 + m • Y))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z z' : O[X], ∀ {k : Type} [Fintype k] [DecidableEq k] {B : Matrix k k R},
      aeval B g.val.val.charpoly = 0 →
      let B' := v • (B - 1)
      let T := aeval B' (twistedNorm (.map τ) p (1 + m • z))
      aeval B' ((1 + m • z') * (1 + m • z)) = 1 ∧
      (star B' * (1 + m • B') = -B' → (1 + m • B') * star T = T) := by
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  have h_inj : (⇑ι).Injective := h_closed.algebraMap_injective
  -- The hypotheses of `exists_isTwistedRoot_of_charpoly_eq` for `Y` can be checked after applying
  -- `ι`.
  have h_rel : Yᴴ * (1 + m • Y) ^ 1 = (-1) ^ 1 * Y := by
    apply map_injective h_inj
    simp [hY, hmv, huv, hv_star, conjTranspose_map _ hι, Matrix.map_neg,
      ← inv_val_eq_conjTranspose, ← mul_assoc, smul_sub, mul_add, Matrix.map_add, map_smul',
      mul_sub, sub_mul, smul_smul]
  obtain ⟨y, z, z', h_roots⟩ := exists_isTwistedRoot_of_charpoly_eq hO hτ_tame hc h_unit hτ hm_star
    hm_tame.left rfl
    (charpoly_map_eq_self_of_smul_sub_one h_inj hιτ hσv hY hP) le_rfl h_rel hY_unit
  refine ⟨z, z', fun {k} _ _ B hB ↦ ?_⟩
  -- `B' = v • (B - 1)` is a root of the characteristic polynomial of `Y`.
  have h_root : aeval (v • (B - 1)) Y.charpoly = 0 := by
    simpa [ι, hB] using aeval_charpoly_dvd_of_smul_sub_one hY B X
  obtain ⟨-, h_inv, h_norm, h_split⟩ := h_roots (B := v • (B - 1)) h_root
  refine ⟨h_inv hm_tame, fun h_rel_B ↦ ?_⟩
  -- The exponents in `exists_isTwistedRoot_of_charpoly_eq` are `0` and `1` here.
  simpa only [h_norm hm_tame, tsub_self, pow_zero, one_mul, pow_one] using
    h_split (by simpa only [pow_one, neg_one_mul] using h_rel_B)

/-- Determinants for one matrix in `New.exists_isNormRoot_and_mem_of_mem`, where `ι` is
`algebraMap O R` and `m = u * M`. Let `O` be integrally closed in `R`, let `ι Y = v • (g - 1)`, let
`B` be a root of the characteristic polynomial of `g`, and let `(1 + m z') (1 + m z)` be `1` at
`B' = v • (B - 1)`. Then `det ((1 + m z) (B'))` is `1 + ι (M * w)` for some `w` over `O`, with
inverse `1 + ι (M * w')` for some `w'` over `O`. -/
lemma New.exists_det_one_add_smul_aeval_eq_of_smul_sub_one {O R n k : Type} [CommRing O]
    [CommRing R] [Algebra O R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (h_closed : IsIntegrallyClosedIn O R) {u M m : O} (hm_eq : u * M = m) {v : R}
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Matrix.map Y (algebraMap O R) = v • (g - 1))
    {B : Matrix k k R} (hB : aeval B g.charpoly = 0) {z z' : O[X]}
    (h_prod : aeval (v • (B - 1)) ((1 + m • z') * (1 + m • z)) = 1) :
    ∃ w w' : O, (1 + algebraMap O R (M * w)) * (1 + algebraMap O R (M * w')) = 1 ∧
      (1 + m • aeval (v • (B - 1)) z).det = 1 + algebraMap O R (M * w) := by
  -- For a polynomial `r` over `O`, the matrix `-r (v • (B - 1))` is killed by the characteristic
  -- polynomial of `-r Y`, since `B` is a root of the characteristic polynomial of `g`.
  set ι : O →+* R := algebraMap O R
  have h_det (r : O[X]) : ∃ w : O, (1 + m • aeval (v • (B - 1)) r).det = 1 + ι (M * w) := by
    have h_killed : aeval (-aeval (v • (B - 1)) r) ((aeval Y (-r)).charpoly.map ι) = 0 := by
      simpa [ι, hB] using aeval_charpoly_dvd_of_smul_sub_one hY B (-r)
    exact exists_det_one_add_smul_eq h_closed (charpoly_monic _) h_killed (Dvd.intro_left u hm_eq)
  obtain ⟨w, hw⟩ := h_det z
  obtain ⟨w', hw'⟩ := h_det z'
  -- Take determinants in `(1 + m z') (1 + m z) = 1` at `v • (B - 1)`.
  have h_prod_eval : (1 + m • aeval (v • (B - 1)) z') * (1 + m • aeval (v • (B - 1)) z) = 1 := by
    simpa only [map_mul, map_add, map_one, map_smul] using h_prod
  have h_inv : (1 + ι (M * w')) * (1 + ι (M * w)) = 1 := by
    rw [← hw, ← hw', ← Matrix.det_mul, h_prod_eval, Matrix.det_one]
  exact ⟨w, w', mul_eq_one_symm h_inv, hw⟩

/-- The root for one characteristic polynomial in
`New.cocyclesSplit_and_isMatchingPair_of_congruence`, in its setting, with `u` and `v` `star`-fixed,
`σ v = v` and `u * m = m`. Suppose `Y s` over `O` has `ι (Y s) = v • (s - 1)` for each `s ∈ L`, and
one `g ∈ L` has `1 + m • Y g` a unit and a `σ`-fixed characteristic polynomial `P`. Then some root
`z` for `P` (`New.IsNormRoot`; among its conditions, its value at each matrix root `B` of `P` has
determinant in `D`) has `γ ∈ L → a ∈ L` for unitary `γ` of characteristic polynomial `P` and
`a * (u • z)(γ)ᴴ = (u • z)(γ)`. -/
lemma New.exists_isNormRoot_and_mem_of_mem {O R n : Type} [CommRing O] [CommRing R] [Algebra O R]
    [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R} {M : O}
    {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} (hm_eq : u * M = m)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D)
    (hu_star : star (algebraMap O R u) = algebraMap O R u) (hv_star : star v = v)
    (hum : algebraMap O R u * algebraMap O R m = algebraMap O R m) (hσv : σ v = v)
    (Y : ∀ s : U (1 : Matrix n n R), s ∈ L → Matrix n n O)
    (hY : ∀ (s : U (1 : Matrix n n R)) (hs : s ∈ L),
      Matrix.map (Y s hs) (algebraMap O R) = v • (s.val.val - 1))
    {g : U (1 : Matrix n n R)} (hg : g ∈ L) (hg_unit : IsUnit (1 + m • Y g hg))
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z : Polynomial R, IsNormRoot n σ p (algebraMap O R u) D g.val.val.charpoly z ∧
      ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = g.val.val.charpoly →
        IsRootQuotient γ (algebraMap O R u • z) a.val → γ ∈ L → a ∈ L := by
  classical
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  -- `q r` is `r` read in the coordinate `v • (X - 1)`
  let q : O[X] →+* R[X] := (compRingHom (v • (X - 1))).comp (mapRingHom ι)
  obtain ⟨z, z', h_at⟩ := exists_twisted_root_of_smul_sub_one hO hτ_tame hc h_unit hm_star hm_tame
    hτ h_closed hιτ hmv huv hv_star hσv (hY g hg) hg_unit hP
  have h_self (γ : U (1 : Matrix n n R)) (hγ : γ.val.val.charpoly = g.val.val.charpoly) :
      aeval γ.val.val g.val.val.charpoly = 0 := by rw [← hγ, aeval_self_charpoly]
  -- The root is `q (1 + m z)`: first the conditions of `IsNormRoot`, then `a ∈ L`.
  refine ⟨q (1 + m • z), ⟨?_, fun γ hγ ↦ ⟨fun _ B hB ↦ ?_, ?_⟩⟩, fun γ a hγ ha ↦ ?_⟩
  · simp [q, hum, Polynomial.map_add, smul_smul, sub_mul]
  · -- The determinant of the root at `B` is a unit `1 + ι (M * w)` of the kind that `D` contains.
    obtain ⟨w, w', h_inv, h_det⟩ : ∃ w w' : O, (1 + ι (M * w)) * (1 + ι (M * w')) = 1 ∧
        (1 + m • aeval (v • (B - 1)) z).det = 1 + ι (M * w) :=
      exists_det_one_add_smul_aeval_eq_of_smul_sub_one h_closed hm_eq (hY g hg) hB (h_at hB).left
    have h_q_eval : aeval B (q (1 + m • z)) = 1 + m • aeval (v • (B - 1)) z := by
      simp [q, ι, AlgHom.map_smul_of_tower, aeval_comp, aeval_map_algebraMap]
    have h_det_eq : (aeval B (q (1 + m • z))).det = 1 + ι (M * w) := by rw [h_q_eval, h_det]
    exact ⟨_, hD _ _ h_inv, h_det_eq.symm⟩
  · -- `B' = v • (γ - 1)` satisfies `star B' * (1 + m • B') = -B'`.
    have hB :
        star (v • (γ.val.val - 1)) * (1 + m • v • (γ.val.val - 1)) = -(v • (γ.val.val - 1)) := by
      simpa only [algebraMap_smul, ι] using
        star_smul_sub_one_mul_one_add_smul_eq_neg (a := ι m) (by rw [hmv, huv]) hv_star γ
    -- `q` commutes with taking norms, as `σ` fixes `v`
    have hq (r : O[X]) : q (r.map τ) = (q r).map σ := by
      simp [q, hσv, Polynomial.map_map, show ι.comp τ = σ.comp ι from RingHom.ext hιτ, map_comp]
    have hT : aeval γ.val.val (twistedNorm (.map σ) p (q (1 + m • z))) =
        aeval (v • (γ.val.val - 1)) (twistedNorm (.map τ) p (1 + m • z)) := by
      simpa [q, ι, aeval_comp] using
        congrArg (aeval γ.val.val) (map_twistedNorm q.toMonoidHom hq p (1 + m • z)).symm
    rw [IsRootQuotient, hT, ← hmv, mul_smul, algebraMap_smul]
    exact (h_at (h_self γ hγ)).2 hB
  -- If `γ ∈ L`, multiply `a * Zᴴ = Z` on the `u`-part, `Z = (1 + m z) (Y γ)`, by the adjoint of the
  -- inverse `1 + m z'`; this shows that `v • (a - 1)` comes from `O`.
  intro hγ_mem
  have h_inv : aeval (v • (γ.val.val - 1)) ((1 + m • z') * (1 + m • z)) = 1 :=
    (h_at (h_self γ hγ)).1
  have h_va_eq : v • a.val.val = v • (aeval (v • (γ.val.val - 1)) (1 + m • z) *
      (aeval (v • (γ.val.val - 1)) (1 + m • z'))ᴴ) := by
    let W : Matrix n n R := (aeval γ.val.val (q (1 + m • z')))ᴴ
    have h_mul : v • (a.val.val * (aeval γ.val.val (ι u • q (1 + m • z)))ᴴ) * W =
        v • aeval γ.val.val (ι u • q (1 + m • z)) * W := congrArg (fun x ↦ v • x * W) ha
    simpa [W, h_inv, huv, hu_star, ι, -algebraMap_smul, mul_comm v, ← map_mul, q, mul_assoc,
      -map_add, -Polynomial.map_add, ← conjTranspose_mul, aeval_comp, smul_smul] using h_mul
  refine (hL a).mpr ⟨u • (z.aeval (Y γ hγ_mem) + (1 + m • z).aeval (Y γ hγ_mem) *
    (z'.aeval (Y γ hγ_mem))ᴴ), ?_⟩
  simp [hm_star, conjTranspose_map _ hι, map_aeval_matrix, ι, smul_sub, ← hmv, hY, add_assoc,
    mul_smul, smul_comm v, h_va_eq, Matrix.map_add, map_smul', mul_add]

/-- Let `O` be profinite and integrally closed in `R`. Let `τ`, with `τ ^ p = 1`, be tame on `O` at
the levels `0` and `m = u * M` (`star m = m`), commute with `star`, and fix some `c` with
`c - star c` a unit. `ι = algebraMap O R` carries `τ` to a `σ` that commutes with `star`;
`mapEnd hσ` applies `σ` to each entry of a unitary matrix. Let `L` be the `σ`-stable group of
unitary `g` over `R` with `v • (g - 1)` over `O`, where `m * v = u` and `u * v = v`. Then (a) the
cocycles in `L` split on the support of `u`, and (b) for any map `j : A → U 1`, the indicator of `L`
and its pull-back along `j` form a matching pair (`New.IsMatchingPair`) for every `D` that holds the
units `1 + ι (M * y)`. -/
lemma New.cocyclesSplit_and_isMatchingPair_of_congruence {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] (h_starModule : StarModule O R)
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} (hσ : ∀ (x : R), σ (star x) = star (σ x))
    {v : R} {M : O} {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} {A : Type*}
    {j : A → U (1 : Matrix n n R)} (hm_eq : u * M = m)
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D) :
    -- (a)
    CocyclesSplit p (algebraMap O R u) L (mapEnd hσ) ∧
    -- (b)
    IsMatchingPair (A := A) hσ p (algebraMap O R u) D j L (indicator L 1 ∘ j) (indicator L 1) := by
  classical
  -- An element `s ∈ L` has `v • (s - 1) = ι Y` with `Y` over `O`, and `1 + m • Y` is a unitary
  -- matrix over `O` that lifts the `u`-part `cutAt s` of `s`. Both claims are transported from `O`:
  -- the first is Hilbert 90 at level `m`, the second uses the root that
  -- `New.exists_isNormRoot_and_mem_of_mem` gives.
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  have h_inj : (⇑ι).Injective := h_closed.algebraMap_injective
  -- `ι u` is an idempotent with `ι u * ι m = ι m`. The relations with `ι m` determine `ι u` and
  -- `v`, so `star` and `σ`, which fix `ι m`, fix them too.
  have hu : ι u * ι u = ι u := by linear_combination (1 - ι u) * hmv + ι m * huv
  have hum : ι u * ι m = ι m := by rw [← hm_eq, map_mul, ← mul_assoc, hu]
  have h_unique {a b : R} (hmb : ι m * b = a) (hab : a * b = b) (ham : a * ι m = ι m) :
      a = ι u ∧ b = v := by
    have ha : a = ι u := by linear_combination (ι u - 1) * hmb - b * hum + (1 - a) * hmv + v * ham
    exact ⟨ha, by linear_combination (b + v) * ha - hab - b * hmv + v * hmb + huv⟩
  have h_fixed (φ : R →+* R) (hφ : φ (ι m) = ι m) : φ (ι u) = ι u ∧ φ v = v := by
    apply h_unique
    · rw [← hmv, map_mul φ, hφ]
    · rw [← map_mul φ, huv]
    · rw [← hφ, ← map_mul φ, hum]
  obtain ⟨hu_star, hv_star⟩ : star (ι u) = ι u ∧ star v = v :=
    h_fixed (starRingEnd R) (by rw [starRingEnd_apply, ← hι, hm_star])
  obtain ⟨hσu, hσv⟩ := h_fixed σ (by rw [← hιτ, hm_tame.apply_eq_self])
  let e : U (1 : Matrix n n O) →* U (1 : Matrix n n R) := map ι hι (one_map_ringHom ι)
  choose Y hY using fun s ↦ (hL s).mp
  have h_lift (s : U (1 : Matrix n n R)) (hs : s ∈ L) :
      ∃ S : U (1 : Matrix n n O), S.val.val = 1 + m • Y s hs ∧ e S = cutAt hu hu_star s := by
    refine mem_range_map hι h_inj isUnit_one _ ?_
    simp [hY, hmv, Matrix.map_add, map_smul', smul_smul, cutAt, cutGL]
    module
  choose S hS hS_cut using h_lift
  have h_norm_mem {δ : U (1 : Matrix n n R)} : δ ∈ L → twistedNorm (mapEnd hσ) p δ ∈ L :=
    twistedNorm_mem (mapEnd hσ) p hL_tw
  refine ⟨fun s hs hN ↦ ?_, ?_, ?_⟩
  · -- the lift of `s` has norm `1` too, so it is a coboundary of some `t ≡ 1` mod `m`
    -- `e` and `cutAt` commute with the twists, so `e` carries the norm of `S s` to that of `s`.
    have h_e_comm (δ : U (1 : Matrix n n O)) : e (mapEnd hτ δ) = mapEnd hσ (e δ) := by
      simp [Units.ext_iff, e, U.map, hιτ, Function.comp_def]
    have h_cut_comm (δ : U (1 : Matrix n n R)) :
        cutAt hu hu_star (mapEnd hσ δ) = mapEnd hσ (cutAt hu hu_star δ) := by
      simp [Units.ext_iff, U.map, hσu, cutAt, cutGL, Matrix.map_add, map_smul']
    have h_norm : e (twistedNorm (mapEnd hτ) p (S s hs)) = e 1 := by
      rw [map_twistedNorm (σ := mapEnd hσ) e h_e_comm, hS_cut,
        ← map_twistedNorm (cutAt hu hu_star) h_cut_comm, hN, map_one, map_one]
    obtain ⟨t, W, ht : S s hs * mapEnd hτ t = t, hW : t.val.val = 1 + m • W⟩ :=
      unitary_hilbert90_at_level hO hτ_tame hc h_unit hτ (S s hs) hm_star hm_tame (hS s hs)
        (map_injective h_inj (congrArg (fun x : U (1 : Matrix n n R) ↦ x.val.val) h_norm))
    have h_et_mem : e t ∈ L := (hL (e t)).mpr ⟨u • W, by
      simp [e, U.map, hW, hmv, mul_comm v, map_smul', Matrix.map_add, smul_smul]⟩
    have h_et_off : (1 - ι u) • (e t).val.val = (1 - ι u) • 1 := by
      simp [e, U.map, hW, hum, Matrix.map_add, map_smul', smul_smul, sub_mul]
    refine ⟨e t, h_et_mem, h_et_off, ?_⟩
    -- On the `u`-part, `t⁻¹ * s * τ t = 1` is `e` applied to `t⁻¹ * S * τ t = 1`.
    have h_cob :
        ι u • (e (t⁻¹ * (S s hs * mapEnd hτ t))).val.val = ι u • (e (t⁻¹ * t)).val.val := by rw [ht]
    simpa [e, U.map, hS, hY, hmv, hu, hιτ, add_mul, mul_assoc, smul_sub, Function.comp_def,
      Matrix.map_add, map_smul', smul_smul, sub_mul, mul_add, mul_sub] using h_cob
  · -- the indicator of `L` is invariant under twisted conjugation by `L`
    simp +contextual [mul_mem_cancel_left, mul_mem_cancel_right, hL_tw, indicator]
  -- The polynomial is that of some `g`, which lies in `L` by the supports.
  rintro _ ⟨g, hg_supp, rfl⟩ hP
  have hg : g ∈ L := by
    rcases hg_supp with ⟨x, hx_supp, rfl⟩ | ⟨δ, hδ_supp, rfl⟩
    · simpa using hx_supp
    · exact h_norm_mem (by simpa using hδ_supp)
  obtain ⟨z, hz_root, hz_mem⟩ := exists_isNormRoot_and_mem_of_mem u hO hτ_tame hc h_unit hm_star
    hm_tame hτ h_closed hm_eq hιτ hmv huv hL hD hu_star hv_star hum hσv Y hY hg
    ⟨(S g hg).val, hS g hg⟩ hP
  exact ⟨z, hz_root, fun γ a hγ ha ↦
    indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem j h_norm_mem (hz_mem γ a hγ ha)⟩

end UnitPairs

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

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']

variable [CMType E'] [Fintype n] [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ)

/-- The subgroup `L` of the finite adelic unitary group over `E'` is a level at which the
indicator functions match above the set `S` of places of `E` and its conjugates: `L` is open and
stable under `σ`, its cocycles split above `S`, and the indicator function of `L` matches its
pull-back to `E`. -/
structure IsMatchingLevel (S : Set (FinPlace E)) (L : Subgroup (Gf E' n)) : Prop where
  /-- `L` is open. -/
  isOpen : L.IsOpen
  /-- `L` is stable under `σ`. -/
  galoisGf_mem_iff (k : Gf E' n) : galoisGf σ k ∈ L ↔ k ∈ L
  /-- The cocycles in `L` are coboundaries above `S`. -/
  cocyclesSplit : CocyclesSplit (finrank E E') (idem (placesAbove E' S)) L (galoisGf σ)
  /-- The indicator function of `L` and its pull-back to `E` form a matching pair above `S`. -/
  isMatchingPairAbove_indicator :
    IsMatchingPairAbove σ μ S L (indicator L 1 ∘ baseChangeGf (E' := E')) (indicator L 1)

end New

end BaseChangeLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.GlobalRoot
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary

The main setting is a cyclic extension `E'/E` of CM fields of prime degree with character `μ`
(`New.IsStep`: `μ` kills `Eˣ`, and each idele `t` of `E` with `μ (t * star t) = 1` is a norm from
`E'` times an element of `Eˣ`) and Galois automorphism `σ`. For a unitary matrix `γ` and a
polynomial `z`, `New.IsRootQuotient γ z a` means `a * z(γ)ᴴ = z(γ)`. The file proves a Hasse
principle for ideles in a single CM field `L` and develops the calculus of this relation. It
combines the two to show that an adelic root for a `σ`-fixed characteristic polynomial is rational
up to a coboundary.

## Main definitions and results

* `New.exists_isSelfAdjoint_principalIdele_mul`: an adele `w` with `w = x * star w`, `x` in `L`,
  becomes conjugation invariant after multiplication by an element of `Lˣ`.
* `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`: the twisted form, for an idele in
  `kerCompNorm L μ` whose norm under a Galois automorphism `g` has this property, where `x` is fixed
  by `g` and `E'[x] = ⊤`. It uses the Artin map, Hasse's norm theorem and Hilbert 90 for ideles.
* `New.U.existsUnique_isRootQuotient`: if `z(γ)` is invertible there is exactly one unitary `a`.
* `New.exists_global_root`: let `z` be a root for `P`, where `P` is the characteristic polynomial of
  a unitary matrix over `E'` and is fixed by `σ`. Then there are a rational `w` and an adelic `c`
  with the following property. Let `x = w * z * σ c`. At every adelic unitary `γ` killed by the
  radical of `P`, `x(γ)` is invertible, and `a = x(γ) / x(γ)ᴴ` satisfies `a * c(γ)ᴴ = c(γ)`.

Notions from other files:
* `New.adeleMap`: For an embedding f: K → L of number fields, the induced ring homomorphism from the
  finite adeles of K to those of L.
* `New.kerCompNorm`: The group of finite ideles of E' whose norm to E is killed by μ.
* `New.U.mapEnd`: The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying
  entrywise a ring endomorphism σ commuting with the involution.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## The Hasse principle for ideles in one CM field

The Hasse principle behind `New.exists_global_root`, in a single CM field `L`.
-/

/-! ## Unitary roots, twisted norms and products of matching pairs -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.U

variable {R : Type*} {S : Type*}
  {n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {γ γ' a c : U (1 : Matrix n n R)} {σ : R →+* R} {z w : R[X]} {p : ℕ} {u v : R} {D : Subgroup Rˣ}
  {x y : Matrix n n R} [CommRing S] [StarRing S]
  {hσ : ∀ (x : R), σ (star x) = star (σ x)}

/-! ### Roots -/

/-! ### Matching pairs and norms -/

/-- Let `u`, `v` be orthogonal self-adjoint idempotents. If `(f, φ)` is a matching pair for `u` and
level `K` and `(f', φ')` one for `v` and level `L`, then the products `(f * f', φ * φ')` form a
matching pair for `u + v` and level `K ⊓ L`. -/
lemma IsMatchingPair.mul {A : Type*} {j : A → U (1 : Matrix n n R)}
    {K L : Subgroup (U (1 : Matrix n n R))} {f f' : A → ℂ} {φ φ' : U (1 : Matrix n n R) → ℂ}
    (h : IsMatchingPair hσ p u D j K f φ) (h' : IsMatchingPair hσ p v D j L f' φ')
    (huv : u * v = 0) (hu_idem : u * u = u) (hv_idem : v * v = v) (hu_star : star u = u)
    (hv_star : star v = v) :
    IsMatchingPair hσ p (u + v) D j (K ⊓ L) (f * f') (φ * φ') := by
  -- For orthogonal idempotents `u`, `v` the product `z * w` of the two roots is a root for `u + v`:
  -- it is `z` on the part cut out by `u`, `w` on the part cut out by `v`, and `1` elsewhere.
  obtain ⟨h_inv, h_match⟩ := h
  obtain ⟨h'_inv, h'_match⟩ := h'
  refine ⟨fun k hk δ ↦ ?_, fun P hP hPσ ↦ ?_⟩
  · -- Invariance under `K ⊓ L` holds factor by factor.
    obtain ⟨hk_K, hk_L⟩ : k ∈ K ∧ k ∈ L := Subgroup.mem_inf.mp hk
    simp only [Pi.mul_apply, h_inv k hk_K δ, h'_inv k hk_L δ]
  -- The supports of the products lie in those of the factors.
  have hP_of_support {f₀ : A → ℂ} {φ₀ : U (1 : Matrix n n R) → ℂ}
      (hf : (f * f').support ⊆ f₀.support) (hφ : (φ * φ').support ⊆ φ₀.support) :
      P ∈ (fun g : U (1 : Matrix n n R) ↦ g.val.val.charpoly) ''
        (j '' f₀.support ∪ twistedNorm (mapEnd hσ) p '' φ₀.support) :=
    Set.image_mono (Set.union_subset_union (Set.image_mono hf) (Set.image_mono hφ)) hP
  obtain ⟨z, ⟨hz_off, hz_root⟩, hz_match⟩ := h_match P (hP_of_support
    (Function.support_mul_subset_left f f') (Function.support_mul_subset_left φ φ')) hPσ
  obtain ⟨w, ⟨hw_off, hw_root⟩, hw_match⟩ := h'_match P (hP_of_support
    (Function.support_mul_subset_right f f') (Function.support_mul_subset_right φ φ')) hPσ
  refine ⟨z * w, ⟨?_, fun γ hγ ↦ ⟨?_, ?_⟩⟩, fun γ r hγ hr ↦ ?_⟩
  · -- `(1 - u) (1 - v) = 1 - (u + v)`.
    have h_off_mul : (1 - u) • z * (1 - v) • w = (1 - u) • (1 : R[X]) * (1 - v) • (1 : R[X]) := by
      rw [hz_off, hw_off]
    grind [smul_mul_smul]
  · -- The determinant of `(z * w)(γ)` is a product of two elements of `D`.
    grind [mul_mem, det_mul]
  · -- `(1 + u (γ - 1)) (1 + v (γ - 1)) = 1 + (u + v) (γ - 1)`.
    obtain ⟨-, hz_norm⟩ := hz_root γ hγ
    obtain ⟨-, hw_norm⟩ := hw_root γ hγ
    have h_norm_mul : twistedNorm (Polynomial.map σ) p (z * w) =
        twistedNorm (Polynomial.map σ) p z * twistedNorm (Polynomial.map σ) p w := by
      simp [twistedNorm_map_eq_prod, Finset.prod_mul_distrib]
    have h_factor : (1 + u • (γ.val.val - 1)) * (1 + v • (γ.val.val - 1)) =
        1 + (u + v) • (γ.val.val - 1) := by
      simp [add_mul, mul_add, smul_smul, huv, mul_comm v u, add_smul, add_assoc]
    rw [h_norm_mul, ← h_factor]
    exact hz_norm.mul hw_norm
  · -- A quotient `r` for `(u + v) z w` is one for `u z` and one for `v w`.
    have hw_off_u : z * u • ((1 - v) • w) = z * u • ((1 - v) • (1 : R[X])) := by
      rw [hw_off]
    have hz_off_v : v • ((1 - u) • z) * w = v • ((1 - u) • (1 : R[X])) * w := by
      rw [hz_off]
    have huzw : u • (z * w) = u • z := by
      simpa [smul_smul, mul_sub, huv] using hw_off_u
    have hvzw : v • (z * w) = v • w := by
      simpa [smul_smul, mul_sub, mul_comm v u, huv] using hz_off_v
    -- multiply the relation for `(u + v) • (z * w)` by `e = u`, and by `e = v`
    have hr_part {e : R} {f₀ : R[X]} (he : e * (u + v) = e) (he_star : star e = e)
        (h_part : e • (z * w) = e • f₀) : IsRootQuotient γ (e • f₀) r.val := by
      rw [← h_part]
      simpa [smul_smul, he, he_star, hu_star, hv_star, IsRootQuotient] using
        congrArg (fun M : Matrix n n R ↦ e • M) hr
    have hu_sum : u * (u + v) = u := by rw [mul_add, hu_idem, huv, add_zero]
    have hv_sum : v * (u + v) = v := by rw [mul_add, mul_comm v u, huv, hv_idem, zero_add]
    have hr_u : IsRootQuotient γ (u • z) r.val := hr_part hu_sum hu_star huzw
    have hr_v : IsRootQuotient γ (v • w) r.val := hr_part hv_sum hv_star hvzw
    simp +contextual [hz_match γ r hγ hr_u, hw_match γ r hγ hr_v]

end New

/-!
## Rationality of adelic roots up to a coboundary

The global step of the comparison of traces for a cyclic extension `E'/E` of prime degree
(`New.IsStep`, with its character `μ`). A root (`New.IsNormRoot`) for a polynomial `P` is an adelic
polynomial `z` whose `σ`-norm `N` satisfies `γ = N(γ) / N(γ)ᴴ` at unitary `γ` with characteristic
polynomial `P`, with a determinant condition given by `μ`.

The proof of `New.exists_global_root` works in the CM fields `E'[X] / (q)` for the prime factors `q`
of `P`, applies the Hasse principle `New.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm` at each
prime factor fixed by `σ`, and glues along the orbits of `σ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spanning criteria, limits of traces and pseudorepresentations

This file gives a criterion for the image of a lattice to span the matrix algebra over the
coefficient ring `O`, using a tame pair with incongruent eigenvalues. It studies uniform
approximation of eigensystems through `New.IsApproximatingMonoid`, and Newton's identities through
`New.newtonPoly`. It proves that over an algebraically closed field of characteristic `0`, a
function obeying every polynomial identity among traces is the trace of a representation. It also
proves that a limit of traces of continuous representations is such a trace.

## Main definitions and results

* `New.exists_rep_of_trace_identities`: over an algebraically closed field of characteristic `0`, a
  function on `G` that obeys every polynomial identity among traces of homomorphisms `G → GL n k` is
  the trace of such a homomorphism with non-degenerate trace form (`New.IsTraceNondeg`).
* `New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace`: a limit, in the sense of
  `IsApproximatingMonoid` (uniform approximation by linear combinations), of traces of continuous
  representations is the trace of a continuous representation.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.
* `New.Selmer.IsLatticeIn`: an `O`-valued representation `u` is conjugate in `GL n ℚ̄_ℓ` to a given
  ℓ-adic representation `r`.

## Relation to the literature

Known result: a function obeying the trace identities is the trace of a representation
(pseudocharacters), and the lattice stable under a family spanning the matrix algebra is unique up
to scalars. Here all polynomial identities among traces are assumed, not only the Frobenius
identity, so no invariant theory is needed.
Semisimple means a non-degenerate trace form on the span of the image, in characteristic 0. The file
also proves that a limit of traces of continuous representations is the trace of a continuous
representation. Source: R. Taylor, Galois representations associated to Siegel modular forms of low
weight, Duke Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et
pseudo-caractères, J. Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

See also `Lib.GaloisRep.WeightCongruence`.
-/

noncomputable section

/-!
## A spanning criterion from a tame pair with incongruent eigenvalues

A criterion for residual absolute irreducibility, in the strong form that the image of the group
spans the matrix algebra over the coefficient ring
(`New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj`). In the application `γ` and `φ`
come from tame inertia and Frobenius at an auxiliary place. A spanning family has an absolutely
irreducible reduction (`New.Selmer.eq_bot_or_eq_top_of_span_eq_top`), and its stable lattice is
unique up to scalars (`New.Selmer.exists_eq_smul_of_conj_eq`).
-/

/-!
## Uniform approximation of eigensystems and pseudorepresentations

* `New.IsApproximatingMonoid`: a closed submonoid of pairs of a value and a family of values, in
  which each value is a uniform limit of linear combinations of the family.
* `New.exists_isApproximatingMonoid_of_mem_uniformClosure`: an eigenfunction in the closure of the
  span of eigenfunctions of operators that do not increase the sup norm gives such an approximation
  of its eigenvalues.
-/

section Pseudorepresentation

open _root_.Filter _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Ideal.Quotient _root_.LinearMap _root_.Module _root_.Matrix.Module _root_.IsAlgClosed _root_.IsUniformAddGroup

namespace New

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] [DecidableEq n]

variable {S : Set (ι → K)} {f : ι → K}

/-- A weak form of the Procesi–Taylor theorem: over an algebraically closed field `k` of
characteristic `0`, a function `T : G → k` that satisfies every polynomial identity holding among
the traces of homomorphisms `G →* GL n k` is the trace of such a homomorphism `r` with
non-degenerate trace form (`New.IsTraceNondeg`). -/
lemma exists_rep_of_trace_identities [IsAlgClosed k] [CharZero k] {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k, IsTraceNondeg (n := n) r ∧ ∀ g : G, (r g).val.trace = T g := by
  -- Extend `T` to a linear form `t` on `k[G]` and divide by the kernel `I` of the pairing
  -- `t (x * y)`. Identities of traces show that the quotient is finite-dimensional, has no
  -- nonzero ideal of square zero, and that `t` takes natural values on idempotents;
  -- Wedderburn's theorem then gives the representation.
  let t : k[G] →ₗ[k] k := linearExtension T
  have h_alg : ∀ B : MvPolynomial k[G] k,
      (∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) → eval t B = 0 :=
    eval_linearExtension_eq_zero h_identities
  have t_comm (x y : k[G]) : t (x * y) = t (y * x) := by
    simpa [trace_mul_comm (m := n) (n := n), sub_eq_zero] using h_alg (X (x * y - y * x))
  let I : Ideal k[G] := pairingKernel t t_comm
  have hI_twoSided : I.IsTwoSided := ⟨by simp_all [I, pairingKernel, mul_assoc, DFunLike.ext_iff]⟩
  let τ : k[G] ⧸ I →ₗ[k] k := liftQ _ t fun x hx ↦ by simpa using LinearMap.congr_fun hx 1
  -- If `x ^ (m + 1) = l ^ m • x`, then `τ x ∈ ℕ l`: the Newton polynomial for the elementary
  -- symmetric function of degree `card n + 1` vanishes on traces, and here it equals
  -- `∏ (τ x - i * l)` over `i ≤ card n`.
  have τ_nat (l : k) (x : k[G] ⧸ I) (hx : ∀ m : ℕ, x ^ (m + 1) = l ^ m • x) :
      ∃ j : ℕ, τ x = j * l := by
    obtain ⟨x, rfl⟩ := mk_surjective (I := I) x
    have h_zero : eval t (rename (fun i : ℕ ↦ x ^ i) (newtonPoly (Fintype.card n + 1) 1)) = 0 := by
      refine h_alg _ fun ρ ↦ ?_
      -- at the traces of the powers of `ρ x` the Newton polynomial is `(card n + 1)!` times the
      -- elementary symmetric function of degree `card n + 1` of the `card n` eigenvalues: `0`
      simp [eval_rename, eval_newtonPoly, trace_pow_eq_sum_roots, card_roots_eq_natDegree,
        Function.comp_def, Multiset.esymm]
    rw [eval_rename] at h_zero
    exact exists_eq_nat_mul_of_eval_newtonPoly_eq_zero τ hx h_zero
  have h_finite : Module.Finite k (k[G] ⧸ I) :=
    finite_quotient_pairingKernel t t_comm h_alg (hI := hI_twoSided)
  -- If `x g x = 0` for all `g`, each `x g` has square zero, so `t (x g) = 0` (`τ_nat` with `l = 0`)
  -- and `x ∈ I`.
  let π : G →* k[G] ⧸ I := (mk I).toMonoidHom.comp (of k G)
  have h_semisimple (x : k[G] ⧸ I) (_hx_span : x ∈ span k (Set.range π))
      (hx : ∀ g : G, x * π g * x = 0) : x = 0 := by
    obtain ⟨x, rfl⟩ := mk_surjective (I := I) x
    refine eq_zero_iff_mem.mpr ?_
    ext g
    have h_sq (m : ℕ) : (mk I x * π g) ^ (m + 1) = (0 : k) ^ m • (mk I x * π g) := by
      cases m <;> simp_all [pow_succ', ← mul_assoc]
    obtain ⟨j, hj⟩ := τ_nat 0 (mk I x * π g) h_sq
    simpa [show τ (mk I x * π g) = t (x * .single g 1) from rfl] using hj
  -- Wedderburn: `π = F ∘ s`, where `s G` spans a product of matrix algebras and `F` is an algebra
  -- map from it to the quotient.
  obtain ⟨b, d, hd, s, F, -, hs_span, hF⟩ :=
    exists_wedderburn (k := k) π (.id G) h_semisimple ⟨by simp⟩
  -- On the product of matrix algebras `τ ∘ₗ F` is a trace, natural on the idempotents
  -- `piMatrixUnit i` (`τ_nat` with `l = 1`) and `card n` at `1`; so `exists_rep_of_trace` applies.
  have hτF_comm (x y : PiMatrix k d) :
      (τ ∘ₗ F.toLinearMap) (x * y) = (τ ∘ₗ F.toLinearMap) (y * x) := by
    simpa using (F x).ind₂ t_comm (F y)
  have hτF_nat (i : Fin b) : ∃ m : ℕ, (τ ∘ₗ F.toLinearMap) (piMatrixUnit i) = m := by
    simpa using τ_nat 1 (F (piMatrixUnit i)) fun m ↦ by
      simp [(isIdempotentElem_map_piMatrixUnit F i).pow_succ_eq]
  have hτF_one : (τ ∘ₗ F.toLinearMap) 1 = Fintype.card n := by
    -- the identity `X 1 - card n` holds among traces, as the trace of `1` is `card n`
    have h_one : eval t (X 1 - ∑ _ : n, 1) = 0 := h_alg _ fun ρ ↦ by simp
    simpa [show τ 1 = t 1 from rfl, sub_eq_zero] using h_one
  obtain ⟨r, hr, hr_trace⟩ :=
    exists_rep_of_trace (n := n) hs_span (τ ∘ₗ F.toLinearMap) hτF_comm hτF_nat hτF_one
  refine ⟨r, hr, fun g ↦ ?_⟩
  calc (r g).val.trace = τ (F (s g)) := hr_trace g
    _ = τ (π g) := congrArg τ (hF g)
    _ = t (.single g 1) := rfl
    _ = T g := by simp [t, linearExtension]

/-- A limit of traces is a trace. Let `N` be a closed submonoid of pairs `(t, φ)` on which
`∑ i, c η i * φ (η, i)` tends to `t` uniformly as `η → 0` (`IsApproximatingMonoid s c N`). For each
`g` let `F g` be a nontrivial filter on `N` along which `t` eventually lies in the complete set `L`
and each `φ x` tends to the trace of `r x g`, with each `r x` continuous. Then some continuous `R`,
whose trace form is non-degenerate on the span of its matrices, has `(tr (R g), (tr (r x g))_x) ∈ N`
for all `g`. -/
lemma GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace [TopologicalSpace G]
    [IsTopologicalGroup G] [IsAlgClosed K]
    [CharZero K] {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (F : G → Filter N) [∀ g : G, (F g).NeBot] {L : Set K}
    (hL : IsComplete L) (h_mem : ∀ g : G, ∀ᶠ p : N in F g, p.val.fst ∈ L)
    {r : (η : Set.Ioi (0 : ℝ)) × Fin (s η) → G →* GL n K}
    (hr_cont : ∀ x : (η : Set.Ioi (0 : ℝ)) × Fin (s η), Continuous (r x))
    (h_tendsto : ∀ (g : G) (x : (η : Set.Ioi (0 : ℝ)) × Fin (s η)),
      (F g).Tendsto (fun p : N ↦ p.val.snd x) (nhds (r x g).val.trace)) :
    ∃ R : G →* GL n K,
      Continuous R ∧ IsTraceNondeg R ∧
      ∀ g : G,
        ((R g).val.trace, fun x : (η : Set.Ioi (0 : ℝ)) × Fin (s η) ↦ (r x g).val.trace) ∈ N := by
  -- Along `F g` the first components have a limit `T g`. The approximation passes to the limit,
  -- so `T` is continuous and obeys the trace identities: it is a trace.
  have fst_cauchy (g : G) : Cauchy ((F g).map fun p : N ↦ p.val.fst) := by
    -- For each `η` the approximating sums converge along `F g`: their differences tend to `0`.
    -- A uniform limit of such families is again Cauchy.
    have sum_diff (η : Set.Ioi (0 : ℝ)) :
        Tendsto (fun q : N × N ↦
            ∑ i, c η i * q.fst.val.snd ⟨η, i⟩ - ∑ i, c η i * q.snd.val.snd ⟨η, i⟩)
          (F g ×ˢ F g) (nhds 0) :=
      ((cauchy_map_iff_tendsto (F g) _).mp
        (tendsto_finsetSum _ fun i _ ↦ (h_tendsto g _).const_mul _).cauchy_map).right
    refine (cauchy_map_iff_tendsto (F g) fun p : N ↦ p.val.fst).mpr ⟨map_neBot, ?_⟩
    exact ((h_apx.tendstoUniformly.comp Prod.fst).sub
      (h_apx.tendstoUniformly.comp Prod.snd)).tendsto_of_eventually_tendsto
        (.of_forall sum_diff) tendsto_const_nhds
  have h_lim (g : G) : ∃ t : K, (F g).Tendsto (fun p : N ↦ p.val.fst) (nhds t) :=
    (hL _ (fst_cauchy g) (tendsto_principal.mpr (h_mem g))).imp fun _ ht ↦ ht.2
  choose T hT using h_lim
  -- The limit system at `g`, as a point of the closed monoid `N`.
  let point (g : G) : N := ⟨(T g, fun x ↦ (r x g).val.trace), h_apx.isClosed_carrier.mem_of_tendsto
    (.prodMk_nhds (hT g) (tendsto_pi_nhds.2 (h_tendsto g))) (by simp)⟩
  have T_cont : Continuous T := by
    have sum_cont (η : Set.Ioi (0 : ℝ)) :
        Continuous fun g : G ↦ ∑ i : Fin (s η), c η i * (r ⟨η, i⟩ g).val.trace := by fun_prop
    exact (h_apx.tendstoUniformly.comp point).continuous (.of_forall sum_cont)
  -- A polynomial `D` that vanishes on all traces vanishes on their limit `T`.
  have T_identities (D : MvPolynomial G K)
      (hD : ∀ x : G →* GL n K, eval (fun g : G ↦ (x g).val.trace) D = 0) : eval T D = 0 := by
    have h_lim : Tendsto (fun η : Set.Ioi (0 : ℝ) ↦
        ∑ i : Fin (s η), c η i * D.eval fun g : G ↦ (r ⟨η, i⟩ g).val.trace) atBot
          (nhds (D.eval T)) :=
      (h_apx.tendstoUniformly_eval D ![point]).tendsto_at 0
    simpa [hD, eq_comm] using h_lim
  obtain ⟨R, hR, trace_R⟩ := exists_rep_of_trace_identities T_identities
  obtain rfl : (fun g ↦ (R g).val.trace) = T := funext trace_R
  exact ⟨R, hR.continuous_of_trace T_cont, hR, fun g ↦ (point g).prop⟩

end New

end Pseudorepresentation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.CuspidalTypes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter

The file proves four results on unitary groups and Galois representations. Here `O_w` is the ring of
integers at a place `w` of `E` with uniformiser `ϖ`, and `χ` is the cyclotomic character.

## Main definitions and results

* `New.Variety.exists_isCuspidalType`: a character of `1 + ϖ M_N(O_w)`, trivial on
  `1 + ϖ² M_N(O_w)`, that is nontrivial on every unipotent radical. It is
  `k ↦ exp (2πi u (tr (b (k - 1))))` for an integral matrix `b` with irreducible characteristic
  polynomial modulo `w` and an additive character `u : E_w / ϖ² → ℚ/ℤ` with `u ϖ ≠ 0`.
* `New.Variety.exists_levelGU_invTransposeGL_le`: an open subgroup that contains the integral points
  trivial at a finite set `S` of places contains a principal level `𝔑` (up to inverse transpose).
  The primes of `𝔑` are those of a given `N` and of a set `B` meeting each pair `w, w̄` of `S`.
* `New.GaloisRep.exists_rep_span_diagonal`: Galois representations `ρ τ`, one for each embedding `τ`
  of `E` in `ℂ`, combine into one representation `r`. This `r` is multiplicity free (the span of its
  image contains the diagonal matrices) and has the prescribed integers among its Hodge–Tate jumps
  at every `τ`. It is built from the semisimplification of the sum of the `ρ τ`, keeping each
  irreducible constituent once.
* `New.Period.aeval_cocharacter_eq_zero`: let `x i ∈ ℂ_p` and integers `κ i` be given. A polynomial
  over `ℂ_p` that vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all `g ∈ G_p` near `1` also vanishes at
  `(T ^ (κ i) x i)_i`, with `T` the variable of the Laurent polynomials over `ℂ_p`.

Notions from other files:
* `New.localCongruence n w m`: the subgroup of `GL_n(E_w)` of integral matrices congruent to `1`
  modulo `ϖ ^ (m + 1)`; so `m = 0` gives `1 + ϖ M_n(O_w)` and `m = 1` gives `1 + ϖ² M_n(O_w)`.
* `New.stdLevel E n`: the integral points of the finite adelic unitary group, the stabiliser of
  `Ô ^ n`.
* `New.Variety.IsCuspidalType`: for every idempotent matrix ε ≠ 0, 1, the character is nontrivial on
  the elements of its group that lie in 1 + εM_n(1 − ε).
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.Gf.trivialOn n S` is the subgroup of elements with component 1 at every place of `S`.
* `New.Period.hodgeTateMaps`: The γ-semilinear maps f : T → ℂ_ℓ with f(gx) = χ(g)^(−u)·g f(x) for g
  near 1; their dimension is the multiplicity `New.Period.jump` of the jump u at γ.

## Relation to the literature

Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. It is stated on
coordinates in C_p as the fact that a polynomial that vanishes at the cyclotomically twisted Galois
translates of a point, near the identity, vanishes along the one-parameter torus. No algebraic
groups or Tannakian categories are used. Source: Serre, Groupes algébriques associés aux modules de
Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

See also `Lib.GaloisRep.WeightCongruence`, `Lib.Adelic.Unitary.CongruenceLevels` and
`Lib.GaloisRep.Main.OddRank`.
-/

/-! ## Existence of a cuspidal type and of a principal level -/

/-!
## Multiplicity-free sums of irreducible constituents with all jumps

`New.GaloisRep.IsSphericalAbove r R J w P` says three things at every place over `w`. The
representation `r` is unramified (crystalline above `ℓ`). `R` relates the multiplicity of each
integer in `J τ` to its multiplicity as a jump at `τ`. `P` kills geometric Frobenius. With
`R = OccursIn` the middle condition reads: every element of `J τ` occurs as a jump.
-/

section MultiplicityFreeSum

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.Metric _root_.Filter _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial

/-- Let `ρ τ` be continuous representations of `Gal(Ω/E)` by matrices over `ℚ̄_ℓ = PadicAlgCl ℓ`
(`(ρ τ).rep`, rows indexed by `(ρ τ).Index`), one for each index `τ` of a finite type. Some
continuous representation `σ` with non-degenerate trace form has as trace the sum of the traces of
the `ρ τ`; it acts on the rows `Σ τ, (ρ τ).Index` of their block diagonal sum. -/
lemma New.GaloisRep.exists_continuous_isTraceNondeg_trace_eq_sum {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {E ι : Type} [Field E] [EmbeddedNumberField E] [Fintype ι] [DecidableEq ι]
    (ρ : ι → PadicRep Gal(Ω/E) ℓ) (ρ_cont : ∀ τ : ι, Continuous (ρ τ).rep) :
    ∃ σ : GalRep ℓ E (Σ τ : ι, (ρ τ).Index),
      Continuous σ ∧
      IsTraceNondeg σ ∧
      ∀ g : Gal(Ω/E), (σ g).val.trace = ∑ τ : ι, ((ρ τ).rep g).val.trace := by
  -- `ρ_sum g` is the block diagonal matrix with the blocks `ρ τ g`. Its trace satisfies all trace
  -- identities, so it is the trace of a semisimple `σ`.
  let ρ_sum : GalRep ℓ E (Σ τ : ι, (ρ τ).Index) := .toHomUnits
    (.comp blockDiagonalAlgHom.toRingHom.toMonoidHom (.pi fun τ ↦ (Units.coeHom _).comp (ρ τ).rep))
  obtain ⟨σ, σ_ss, σ_trace⟩ : ∃ σ : GalRep ℓ E (Σ τ : ι, (ρ τ).Index),
      IsTraceNondeg σ ∧ ∀ g : Gal(Ω/E), (σ g).val.trace = (ρ_sum g).val.trace :=
    exists_rep_of_trace_identities fun _ h_vanish ↦ h_vanish ρ_sum
  replace σ_trace (g : Gal(Ω/E)) : (σ g).val.trace = ∑ τ, ((ρ τ).rep g).val.trace := by
    simp [σ_trace, ρ_sum, trace_blockDiagonal']
  refine ⟨σ, σ_ss.continuous_of_trace ?_, σ_ss, σ_trace⟩
  simp only [σ_trace]
  fun_prop

end MultiplicityFreeSum

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Properties of a Kuga–Sato tower, Hecke operators at split places, torsion counts and levels

The structure `New.Variety.Model` collects the geometry of a tower of Kuga–Sato varieties that the
point count uses. K(𝔑) denotes the principal level `New.Variety.levelGU n 𝔑`. τ_{w,j} denotes the
Hecke element `New.Variety.heckeSum` at a safe split place w of E. The file shows that these
elements lie in the Hecke algebra of K(𝔑). It counts the `I`-torsion of the adelic module
`New.AdelicTorsion E n`: it has N(I) ^ card n elements, where N(I) is the norm of the ideal I. It
proves finiteness statements for multiplication by integers on the abelian schemes of a family
`X : New.ThetaFamily D Z τ`.

## Main definitions and results

* `New.Variety.Model`: the tower of varieties with its properties.
* `New.Variety.asAlgebraHom_heckeSum`: τ_{w,j} acts on K(𝔑)-fixed vectors as a central element times
  the j-th Hecke operator of GL_n(E_w); `New.Variety.tauHecke` is τ_{w,j} in the Hecke algebra.
* `New.Variety.Model.exists_isHeckeAction`: the commuting operators on F(Z), for the base Z of a
  model and a functor F with descent.
* `New.card_torsionBySet_adelicTorsion`: for `I ≠ 0` the `I`-torsion of `New.AdelicTorsion E n` has
  `N(I) ^ card n` elements.
* `New.Variety.exists_level_conj_mem`: a principal level deep enough for finitely many isogenies.

Notions from other files:
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.conjAtSplit w g`: for a split place w, the adelic matrix that is g⁻ᵀ at w, the
  conjugate of g at w̄, and 1 elsewhere.
* `New.Variety.heckeSum n k w j`: the Hecke element τ_{w,j}, the sum of
  `New.Variety.invHeckeIsogeny w U` over the subspaces U of dimension j.
* `New.Variety.IsSafe`: Safe places w of E: the place u of ℚ(√−d₀) below w satisfies
  `New.GaloisRep.IsSplitPrimeToDisc`, and 𝔑 lies neither in w nor in any place above ū.

## Relation to the literature

Known result: Hecke algebra of a pair acting by correspondences on the base of a tower. Here only a
semigroup acts, and only far enough up the tower, and the algebra is a subalgebra of the group ring.
The cohomology theory may be any functor to modules for which the base is the invariants of each
cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971, ch. 3
and 7–8.

See also `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert` and
`Lib.Shimura.AbelianScheme.IsogenyFlatness`.
-/

noncomputable section

/-!
## The tower of varieties and its required properties

Conventions: `New.Variety.levelGU n 𝔑` is the principal level K(𝔑) in the similitude group
`New.Variety.GU`; `New.Variety.GUPlus` is the monoid of similitudes with integral inverse;
`New.Variety.ModuliPoint E n ν` is the type of analytic points a = (frame, reflection, ν marked
vectors), with isomorphisms `New.Variety.ModuliPoint.IsLevelIso` and the action a·(g, α)
`New.Variety.ModuliPoint.act`.
-/

/-!
## Hecke elements τ_{w,j} at safe split places and their operators

* `New.Variety.conj_conjAtSplit`, `New.Variety.conjAtSplit_dualComponent` (with its two parts
  `New.Variety.conjAtSplit_dualComponent_mem_levelGU` and
  `New.Variety.commute_inv_conjAtSplit_dualComponent_mul`): the embedding `New.Variety.conjAtSplit`
  of GL_n(E_w) into the similitudes `New.Variety.GU` and its retraction `New.Variety.dualComponent`.
-/

section LocalHecke

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued

namespace New.Variety

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n]
  {𝔑 : 𝓞 E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {k W : Type} [CommRing k] [AddCommGroup W] [Module k W]
  {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E} (g : GL n (LocField w.1))
  (s s' : SafePlace 𝔑 × ℕ) {x : W}

/-! ### The level, place by place -/

/-- Let w be split with 𝔑 ∉ w̄, and let κ ∈ K(𝔑). Then `conjAtSplit w (dualComponent w κ)`, the
unitary element equal to κ at w and to 1 away from w and w̄, lies in K(𝔑). -/
lemma conjAtSplit_dualComponent_mem_levelGU (h_notMem : 𝔑 ∉ (star w.val).asIdeal)
    {κ : GL n (𝔸f E)} (hκ : κ ∈ levelGU n 𝔑) :
    conjAtSplit w (dualComponent w κ) ∈ levelGU n 𝔑 := by
  have hκ_int : κ ∈ intGL n (Ô E) := (Subgroup.mem_inf.mp hκ).right.left
  have h_int : conjAtSplit w (dualComponent w κ) ∈ intGL n (Ô E) :=
    conjAtSplit_mem_intGL_iff.mpr ((invTransposeGL_mem_intGL _).mpr (mem_intGL_Ô.mp hκ_int _))
  -- At a place `u` containing `𝔑` the element agrees with `κ` (if `u = w`) or with `1`, since
  -- `u ≠ star w` by `h_notMem`.
  refine mem_levelGU_of_map_evalAt_eq (conjAtSplit_mem_GU _) h_int fun u hu ↦ ?_
  by_cases huw : w = u
  · subst huw
    exact ⟨κ, hκ, evalAt_conjAtSplit _⟩
  · refine ⟨1, one_mem _, ?_⟩
    simp (disch := grind [star_star]) [evalAt_conjAtSplit_of_ne]

/-- Both `conjAtSplit_dualComponent_mem_levelGU` and `commute_inv_conjAtSplit_dualComponent_mul`:
for w split with 𝔑 ∉ w̄ and κ ∈ K(𝔑), c = `conjAtSplit w (dualComponent w κ)` lies in K(𝔑), and
c⁻¹κ commutes with the whole image of `conjAtSplit w`. -/
lemma conjAtSplit_dualComponent (h_notMem : 𝔑 ∉ (star w.val).asIdeal) {κ : GL n (𝔸f E)}
    (hκ : κ ∈ levelGU n 𝔑) :
    conjAtSplit w (dualComponent w κ) ∈ levelGU n 𝔑 ∧
    ∀ m : GL n (LocField (w : FinPlace E)),
      Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ) (conjAtSplit w m) :=
  ⟨conjAtSplit_dualComponent_mem_levelGU h_notMem hκ,
    commute_inv_conjAtSplit_dualComponent_mul (Subgroup.mem_inf.mp hκ).left⟩

/-- Let w̄ ∤ 𝔑 and let b be a combination of elements g of D. Assume that each g in D lies in
`New.Variety.GUPlus` and commutes with everything commuting with the local group at w. If in every
representation b sends K(𝔑)-fixed vectors to vectors fixed by the preimage of K(𝔑) under
`New.Variety.conjAtSplit` at w, then b lies in the Hecke algebra `heckeAlgebra n k 𝔑`: the
combinations of elements of `GUPlus E n` that in every representation send K(𝔑)-fixed vectors to
K(𝔑)-fixed vectors. -/
lemma mem_heckeAlgebra_of_mem_fixedToEigen (h_notMem : 𝔑 ∉ (star w.val).asIdeal)
    {D : Set (GL n (𝔸f E))} {b : MonoidAlgebra k (GL n (𝔸f E))} (hb : b ∈ spanOn k D)
    (hD_GUPlus_comm : ∀ g ∈ D, g ∈ GUPlus E n ∧
      ∀ d : GL n (𝔸f E), (∀ m : GL n (LocField (w : FinPlace E)), Commute d (conjAtSplit w m)) →
        Commute d g)
    (h_fixed : b ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w)) :
    b ∈ heckeAlgebra n k 𝔑 := by
  have hD_GUPlus : D ⊆ GUPlus E n := fun g hg ↦ (hD_GUPlus_comm g hg).left
  refine ⟨Submodule.span_mono (Set.image_mono hD_GUPlus) hb, fun W' _ _ π y hy κ ↦ ?_⟩
  -- Write `κ = c * (c⁻¹ * κ)` with `c = conjAtSplit w (dualComponent w κ)`: the second factor
  -- commutes with `b` and fixes `y`, and `c` fixes `b y` by `h_fixed`.
  have hκ_GU : κ.1 ∈ GU E n := (Subgroup.mem_inf.mp κ.prop).left
  set c : GL n (𝔸f E) := conjAtSplit w (dualComponent w κ.1)
  have hc : c ∈ levelGU n 𝔑 := conjAtSplit_dualComponent_mem_levelGU h_notMem κ.prop
  have hb_comm : Commute (MonoidAlgebra.of k _ (c⁻¹ * κ.1)) b := by
    refine .span_right ?_ _ hb
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨-, hg_comm⟩ := hD_GUPlus_comm g hg
    exact (hg_comm _ (commute_inv_conjAtSplit_dualComponent_mul hκ_GU)).map _
  have h_comm_y : π c (π.asAlgebraHom (MonoidAlgebra.of k _ (c⁻¹ * κ.1) * b) y) =
      π c (π.asAlgebraHom (b * MonoidAlgebra.of k _ (c⁻¹ * κ.1)) y) := by
    rw [hb_comm.eq]
  calc π κ.1 (π.asAlgebraHom b y) = π c (π.asAlgebraHom b y) := by
        simpa [hy κ, hy ⟨c⁻¹, inv_mem hc⟩] using h_comm_y
    _ = (1 : k) • π.asAlgebraHom b y := h_fixed hy ⟨dualComponent w κ, hc⟩

/-! ### The Hecke elements -/

/-- Let `x` be fixed by the level K(𝔑), and let `w` be the safe place of the pair `s = (w, j)`. Then
`x` is fixed by GL_n(O_w) (`New.localIntGL`), acting through `New.Variety.conjAtSplit w`. -/
lemma SafePlace.mem_levelSpace_conjAtSplit (hx : x ∈ levelSpace π (levelGU n 𝔑)) :
    x ∈ levelSpace (π.comp (conjAtSplit s.1)) (localIntGL n (s.1.val : FinPlace E)) := by
  intro a
  -- `conjAtSplit _ a` is a unitary similitude with integral entries, and it is `1` at every place
  -- dividing `𝔑`, which is neither the safe place nor its conjugate.
  have h_int : conjAtSplit s.1 a ∈ intGL n (Ô E) := conjAtSplit_mem_intGL_iff.mpr a.prop
  have h_one (u : FinPlace E) (hu : 𝔑 ∈ u.asIdeal) :
      (conjAtSplit s.1 a).map (evalAt u) = (1 : GL n (𝔸f E)).map (evalAt u) := by
    simp (disch := grind [IsSafe, below_star, star_star]) [evalAt_conjAtSplit_of_ne]
  exact hx ⟨_, mem_levelGU_of_map_evalAt_eq (conjAtSplit_mem_GU _) h_int
    fun u hu ↦ ⟨1, one_mem _, h_one u hu⟩⟩

/-- Let `s = (w, j)` with `w` a safe place, and let `x` be fixed by K(𝔑) in the representation `π`.
Then τ_{w,j} sends `x` to the j-th Hecke operator of GL_n(E_w) (acting through
`conjAtSplit w`) applied to `x`, followed by the central scalar of the inverse of
`New.Variety.uniformizerNorm w ^ j`. -/
lemma asAlgebraHom_heckeSum (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (heckeSum n k s.1 s.2) x =
      π (centralScalar (uniformizerNorm s.1.val ^ s.2)⁻¹)
        (heckeGL (π.comp (conjAtSplit s.1)) s.2 x) := by
  -- Both sides are sums over the subspaces `U` of dimension `s.2`, and they agree term by term:
  -- in each term of τ the power of the uniformiser's norm is `finrank U`, that is `s.2`.
  have h_sum : heckeSum n k s.1 s.2 =
      ∑ U ∈ {U : Submodule (ResField (s.1.val : FinPlace E)) (n → ResField (s.1.val : FinPlace E)) |
          finrank (ResField (s.1.val : FinPlace E)) U = s.2},
        MonoidAlgebra.of k (GL n (𝔸f E)) (centralScalar (uniformizerNorm s.1.val ^ s.2)⁻¹ *
          conjAtSplit s.1 (transposeGL (basicCosetRep U))) :=
    Finset.sum_congr rfl fun U hU ↦ by rw [invHeckeIsogeny, (Finset.mem_filter.mp hU).right]
  simp [h_sum, heckeGL_eq_sum (SafePlace.mem_levelSpace_conjAtSplit s h)]

/-- For `s = (w, j)` with `w` a safe place, τ_{w,j} lies in the Hecke algebra of the level K(𝔑). -/
lemma heckeSum_mem_heckeAlgebra : heckeSum n k s.1 s.2 ∈ heckeAlgebra n k 𝔑 := by
  -- the level is prime to the conjugate of the safe place
  obtain ⟨-, -, h_conj_prime⟩ := s.1.prop
  have h_notMem : 𝔑 ∉ (star (s.1.val : FinPlace E)).asIdeal := h_conj_prime _ (below_star _)
  -- the last argument is membership in `fixedToEigen`: for every representation `π` on a module
  -- `W` and every `y` fixed by K(𝔑), `τ y` is fixed by the preimage of K(𝔑) under `conjAtSplit`
  refine mem_heckeAlgebra_of_mem_fixedToEigen h_notMem heckeSum_mem_spanOn ?_ fun W _ _ π y hy a ↦
    ?_
  · -- The terms of `τ` are a central element times an element in the image of `conjAtSplit`.
    rintro _ ⟨U, rfl⟩
    refine ⟨invHeckeIsogeny_mem_GUPlus _ U, fun d hd ↦ ?_⟩
    rw [invHeckeIsogeny]
    exact (commute_scalar_GL _ d).mul_right (hd _)
  · -- `τ y` is a central translate of a Hecke operator applied to `y`, and the latter vector is
    -- fixed by `localIntGL`.
    have h_sph : heckeGL (π.comp (conjAtSplit s.1)) s.2 y ∈
        levelSpace (π.comp (conjAtSplit s.1)) (localIntGL n _) :=
      (isHeckeFunction_basicDoubleCoset _).heckeFun_mem (SafePlace.mem_levelSpace_conjAtSplit s hy)
    -- `a` maps into the level, so it is integral at the safe place
    have h_a_int : conjAtSplit s.1 a ∈ intGL n (Ô E) :=
      (Subgroup.mem_inf.mp (Subgroup.mem_comap.mp a.prop)).right.left
    rw [asAlgebraHom_heckeSum s hy]
    refine map_mem_levelSpace_of_commute h_sph (fun κ ↦ ?_)
      ⟨a, conjAtSplit_mem_intGL_iff.mp h_a_int⟩
    -- the central element commutes with the image of `conjAtSplit`
    simp [commute_scalar_GL, Commute.map]

/-- For s = (w, j), with w a safe split place and j a natural number, the element τ_{w,j} as a
member of the Hecke algebra of level K(𝔑) over k. The pair is one argument so that words in
these elements are lists. -/
def tauHecke : heckeAlgebra n k 𝔑 := ⟨heckeSum n k s.1 s.2, heckeSum_mem_heckeAlgebra s⟩

end

open _root_.LinearMap _root_.Submodule

/-! ### The operators on the base of a model -/

end New.Variety

end LocalHecke

/-!
## Adelic torsion and multiplication by integers

Degrees and torsion on the abelian schemes of a family `X : New.ThetaFamily D Z τ`.

`New.ThetaObject X T` is a point `T ⟶ Z` of the base `Z` of the family. For such a point `y`,
`y.groupScheme` is the abelian scheme over `T` pulled back along it, and `𝟙_ _ ⟶ y.groupScheme` is
the group of its sections. `New.AdelicTorsion E n` is the module `(𝔸f E / Ô E)ⁿ`, an adelic model of
`(E / 𝓞 E)ⁿ`.
-/

/-! ## Levels for finitely many isogenies, torsion classes and finite index -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.PELDataExistence
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian

PEL data (`New.PEL`) are the arithmetic input of the moduli problem; this file constructs them.

* `New.Variety.exists_lagrangian`: an isotropic set lies in a self-annihilating subgroup.
* `New.Variety.IsSafeGoodPEL`: PEL data of given rank, level and `β`, good at all safe places.
* `New.Variety.exists_pel`: PEL data of any nonzero rank at every nonzero level divisible by some
  `N` that lies in none of the places of a given finite set `B`, good at all safe places.

Conventions: `CMBase E` is a CM type `Φ` together with a base place `v₀`; `Φ v` is the embedding the
CM type picks at `v`, `ψf` the standard character of the finite adeles, `xiForm ξ x y = ξ yᴴ x`,
`Ô E` the integral finite adeles, and `torsionClass` the quotient map onto
`AdelicTorsion E (Fin n)`, whose kernel is the vectors with entries in `Ô E`.

Notions from other files:
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.Variety.IsSafe 𝔑 w` (for `ℚ(√−d)` in `E`): the place u of ℚ(√−d) below w contains some
  (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its conjugate, and 𝔑 lies neither in w nor in any place
  above ū.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.FractionalIdeal _root_.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Variety.ThetaNull _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.New.QuadField _root_.Quotient _root_.Ideal.Quotient

/-- On integers, the map `𝓞 (QuadField d) → 𝓞 E` induced by the inclusion is the algebra map. -/
lemma mapRingHom_algebraMap_eq {d : ℕ} {E : Type} [Field E] [NumberField E]
    [HasQuadSubfield d E] :
    RingOfIntegers.mapRingHom (algebraMap (QuadField d) E) = algebraMap (𝓞 (QuadField d)) (𝓞 E) :=
  rfl

/-- A purely imaginary `ξ` (`star ξ = -ξ`) has real part `0` under every embedding `Φ v` of the
CM type. -/
lemma re_Φ_eq_zero_of_star_eq_neg {E : Type} [Field E] [CMBase E] {ξ : E}
    (hξ_star : star ξ = -ξ) (v : InfinitePlace E) : (Φ v ξ).re = 0 := by
  have h_conj : (Φ v (star ξ)).re = (Φ v (-ξ)).re := by rw [hξ_star]
  exact self_eq_neg.mp (by simpa using h_conj)

/-- PEL data `D` as `exists_pel` supplies them at the level `𝔑`: rank `n`, level `𝔑`,
`β = (1 + √-d) / 2`, and good reduction (`New.PEL.IsGoodAt`) at every place `w` that is safe for
`𝔑` (`New.Variety.IsSafe 𝔑 w`). -/
structure IsSafeGoodPEL (d n : ℕ) {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] (𝔑 : 𝓞 E) (D : PEL E) : Prop where
  /-- The data have rank `n`. -/
  rank_eq : D.rank = n
  /-- The data have level `𝔑`. -/
  level_eq : D.level = 𝔑
  /-- The element `β` of the data is the image of `(1 + √-d) / 2`. -/
  beta_eq : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  /-- The data are good at every place that is safe for the level. -/
  isGoodAt_of_isSafe : ∀ w : FinPlace E, IsSafe 𝔑 w → D.IsGoodAt w.asIdeal

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.MarkedPairs
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenline reflections of a separable matrix, and the term of the count at a marked triple

Invariance properties of the terms of the point count `New.Variety.countTerm`, a function on
GL_n(E)-orbits of triples (coset xK, rational matrix y, index μ of a root), the type
`MarkedTriple (levelGU n 𝔑) n`.

* `New.Variety.isReflection_markedReflection` and
  `New.Variety.exists_eq_markedReflection_iff_of_ratConj_eq` (bundled as
  `New.Variety.isReflection_markedReflection_and_exists_eq_iff`): for y with separable
  characteristic polynomial, the matrices `New.Variety.markedReflection y i` are reflections, and
  each reflection that commutes with y equals exactly one of them.
* `New.Variety.countTerm_mk`: the term of an orbit may be computed at any representative.
* `New.Variety.finsum_countTerm_eq_sum`: the weighted count as a finite sum over the support of the
  count of weight 1.

`New.Variety.IsReflection J` says J = u wᵀ - 1 with w · u = 2. `New.Variety.ratConj z` conjugates by
Φ_{v₀}(z), the image of z in GL_n(ℂ) under the fixed embedding Φ v₀ : E → ℂ used throughout.
`New.Variety.IsSignedFrame x J` says that x is a frame for a rational form whose signature is given
by J.

Notions from other files:
* `New.Variety.heckeAlgebra`: the Hecke algebra of level K(𝔑): the subalgebra of elements ∑ a_g [g]
  of ℂ[GL_n(𝔸_f)] that are supported on `GUPlus E n` and whose function ∑ a_g 1_{gK} is left
  K(𝔑)-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.toFinGL`: The diagonal embedding of GL_n(E) in GL_n of the finite adeles of E.
* `New.Variety.heckeCosetFn f`: for f = ∑ a_g [g] in the Hecke algebra, the function ∑ a_g 1_{gK} on
  the cosets of the level `K`.
* `New.Variety.eigenReflection ε y μ`: if `ε` holds, the matrix `New.Variety.markedReflection y μ`,
  a polynomial in Φ_{v₀}(y) that is `1` on the eigenline of the `μ`-th listed root of the
  characteristic polynomial and `-1` on the other eigenlines; if `ε` fails, the identity.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` and `Lib.Shimura.TraceFormula.MarkedDefiniteSums` for
sources.
-/

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Lagrange _root_.MulAction _root_.Quotient _root_.MulAction.Quotient _root_.ConjAct

namespace New.Variety

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {x g : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ} {y : GL n E} {𝔑 : 𝓞 E} {f : heckeAlgebra n ℂ 𝔑}

/-- If the unweighted count `countTerm ε f 1` has finite support, the count with weight `w` is a
finite sum over that support. For the chosen representative `(xK, y, μ)` of an orbit, the weight is
read at the characteristic polynomial of `y` and at the mark `μ`. -/
lemma finsum_countTerm_eq_sum {ε : Prop} (w : E[X] → n → ℂ)
    (h_fin : (countTerm ε f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm ε f w c =
      ∑ c ∈ h_fin.toFinset, countTerm ε f 1 c * w c.out.2.1.val.charpoly c.out.2.2 := by
  -- The weight `w` factors out of each term, so the terms vanish off the support of
  -- `countTerm ε f 1`.
  have h_term (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) :
      countTerm ε f w c = countTerm ε f 1 c * w c.out.2.1.val.charpoly c.out.2.2 := by
    rcases h_out : c.out with ⟨q, z, μ⟩
    simp [countTerm, h_out, ite_mul]
  rw [funext h_term, finsum_eq_sum_of_support_subset]
  -- The remaining goal: the support of the weighted term lies in that of `countTerm ε f 1`.
  simp

/-- For `x` in the level `K = levelGU n 𝔑`, the function `heckeCosetFn f` of an element `f` of the
Hecke algebra takes the same value at the cosets of `x⁻¹ g x` and of `g`. -/
lemma heckeAlgebra.heckeCosetFn_conj (hx_level : x ∈ levelGU n 𝔑) :
    heckeCosetFn f (x⁻¹ * g * x) = heckeCosetFn f g := by
  -- `f` sends the basis vector of the coset `K` to the vector `v` whose coefficients are the values
  -- of `heckeCosetFn f`; as `f` lies in the Hecke algebra, `v` is fixed by `x ∈ K`.
  set π := Representation.ofMulAction ℂ (GL n (𝔸f E)) (GL n (𝔸f E) ⧸ levelGU n 𝔑)
  set v : MonoidAlgebra ℂ (GL n (𝔸f E) ⧸ levelGU n 𝔑) :=
    π.asAlgebraHom f.val (MonoidAlgebra.single ⟦1⟧ 1)
  have h_fixed : π x v = v := by simpa using f.2.2 single_one_mem_levelSpace ⟨x, hx_level⟩
  calc heckeCosetFn f ↑(x⁻¹ * g * x) = v.coeff (x⁻¹ • ↑g) := by
        simp [v, π, cosetFn, QuotientGroup.mk_mul_of_mem _ hx_level]
    _ = (π x v).coeff (x • x⁻¹ • ↑g) := (Representation.coeff_ofMulAction_smul x v _).symm
    _ = heckeCosetFn f ↑g := by rw [h_fixed, smul_inv_smul, heckeCosetFn, cosetFn]

/-- If the function `heckeCosetFn f` of an element `f` of the Hecke algebra does not vanish at the
coset of `g`, then `g` lies in `GUPlus E n`, the similitudes whose inverse has integral
entries. -/
lemma heckeAlgebra.mem_GUPlus_of_ne_zero (hg_ne : heckeCosetFn f g ≠ 0) : g ∈ GUPlus E n := by
  -- `g` lies in the coset of some `d` in `GUPlus E n`, and the level is contained in `GUPlus E n`.
  obtain ⟨d, hd_mem, hd_coset⟩ : ∃ d ∈ GUPlus E n, (d : GL n (𝔸f E) ⧸ levelGU n 𝔑) = g :=
    spanOn.exists_mem_of_cosetFn_ne_zero f.2.1 hg_ne
  simpa using mul_mem hd_mem (mem_GUPlus_of_mem_levelGU (QuotientGroup.eq.mp hd_coset))

open scoped _root_.Classical in
/-- The term `countTerm ε f w` of the orbit of the triple `(xK, y, μ)` may be computed at this
triple: if `x` is a signed frame for `eigenReflection ε y μ`, it is
`heckeCosetFn f (invAutInFrame y x) * w (charpoly y) μ` with `invAutInFrame y x = x⁻¹ y⁻¹ x`, and
otherwise it is `0`. (`countTerm` itself reads a chosen representative.) -/
lemma countTerm_mk {ε : Prop} {μ : n} {w : E[X] → n → ℂ} :
    countTerm ε f w ⟦(x, y, μ)⟧ =
      if IsSignedFrame x (eigenReflection ε y μ) then
        heckeCosetFn f (invAutInFrame y x) * w y.val.charpoly μ
      else 0 := by
  -- The chosen representative of the orbit is the translate of `(x, y, μ)` by some `z`.
  obtain ⟨z, hz : (⟦toFinGL z * x⟧, z * y * z⁻¹, μ) = _⟩ :=
    mk_out (s := orbitRel (GL n E) (MarkedTriple (levelGU n 𝔑) n)) (⟦x⟧, y, μ)
  -- The chosen representative of the coset of `toFinGL z * x` is `toFinGL z * x * k`, `k` in the
  -- level.
  obtain ⟨⟨k, hk_level⟩, hk_out⟩ := QuotientGroup.mk_out_eq_mul (levelGU n 𝔑) (toFinGL z * x)
  have h_charpoly : (z * y * z⁻¹).val.charpoly = y.val.charpoly := by simp
  have h_aut : invAutInFrame (z * y * z⁻¹) (toFinGL z * x * k) = k⁻¹ * invAutInFrame y x * k := by
    simp [invAutInFrame, mul_assoc]
  -- Conjugation by `k` does not change the value of `f`.
  rw [← heckeAlgebra.heckeCosetFn_conj hk_level, countTerm, ← hz]
  -- Neither the signature condition nor the characteristic polynomial sees `z` and `k`.
  dsimp only
  rw [hk_out, h_aut, h_charpoly, ← ratConj_eigenReflection, mul_assoc,
    ← isSignedFrame_mul_iff z (inv_mem (Subgroup.mem_inf.mp hk_level).left), mul_inv_cancel_right]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.DefiniteTrace
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Variety.DefiniteClass end GRHReadable.New.Variety.DefiniteClass
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trace formula for algebraic forms, finiteness of signed frame classes, the definite side

This file gives a trace formula for a Hecke operator on a finite-dimensional space of algebraic
forms, computed from class representatives with weights. It also shows that only finitely many
double cosets GL_n(E) x (GU ∩ V), with V an open subgroup, contain a signed frame. These results
serve the definite side of the comparison of traces. There the trace of a regular Hecke element on
forms supported on definite frames is written as a sum over orbits of triples.

## Main definitions and results

* `New.trace_eq_weighted_sum`: the trace of the twisted Hecke operator `T` on a finite-dimensional
  space of algebraic forms, from representatives `r i` with weights `w i`.
* `New.Variety.finite_isSignedFrame_classes`: for an open subgroup V, only finitely many double
  cosets GL_n(E) x (GU ∩ V) contain a signed frame.
* `New.Variety.definiteForms`: the forms with values in a representation `ξ` of `GL n E` that
  are left `GL n E`-equivariant, vanish off the definite frames and are right invariant under the
  level.
* `New.Variety.definiteForms.rep`: the action of the Hecke algebra `New.Variety.heckeAlgebra` on it.
* `New.Variety.finite_definiteForms`, `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`: finite dimension, finite support and the
  trace formula.

Notions from other files:
* `New.levelSpace π K`: The vectors fixed by the subgroup `K` under the representation `π`; here
  `π` is `New.rightRegular`, the action of `G` on functions `G → W` by right translation.
* `New.Variety.GU`: The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some
  rational `c > 0` and unit `ε` of `Ẑ`, that is, the frames of the forms `c • 1`.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.IsRegularHecke`: a(x⁻¹y⁻¹xK) ≠ 0 forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## Trace of a Hecke operator from weighted class representatives

The identity of a space `M` of equivariant forms is written as a weighted sum of maps that factor
through `W` by evaluation at representatives `r i`; the trace then moves over to `W`.
-/

/-!
## Finiteness of double cosets carrying signed frames

An element `x` is a frame for a rational matrix β (`New.Variety.IsFrameFor`) if xᴴ β x is a unit of
Ẑ times the identity. `New.Variety.IsSignedFrame x ℓ` asks for such a β that is positive definite at
all infinite places other than the base place v₀ given by `CMBase E`, and such that β ℓ is positive
definite at v₀.
-/

/-!
## Definite forms, their Hecke action and their trace

Conventions: `New.Variety.IsSignedFrame x 1` says that `x` is a frame for a rational form that is
positive definite at every infinite place (a definite frame).
-/

section DefiniteTrace

open _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.Quotient _root_.Set.Quotient _root_.Submodule

open scoped _root_.NumberField

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

lemma mem_GU_of_mem_levelGU {k : GL n (𝔸f E)} (hk : k ∈ levelGU n 𝔑) : k ∈ GU E n :=
  levelGU_le_GU hk

namespace DefiniteClass

/-- The definite frames are the elements of the cosets `y x_j K`. -/
lemma isSignedFrame_one_iff (g : GL n (𝔸f E)) :
    IsSignedFrame g 1 ↔
      ∃ (j : DefiniteClass n 𝔑) (y : GL n E), j.coset y = QuotientGroup.mk g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, y, k, rfl⟩ := exists_eq_map_mul_rep_mul toFinGL (levelGU n 𝔑) out_eq g
    -- Here `g = y x k` with `x = c.out`; moving it by `y⁻¹` and `k⁻¹` gives `x`.
    have hc : IsSignedFrame c.out 1 := by
      simpa [mul_assoc, ratConj] using hg.mul y⁻¹ (inv_mem (mem_GU_of_mem_levelGU k.prop))
    exact ⟨⟨c, hc⟩, y, (QuotientGroup.mk_mul_of_mem _ k.prop).symm⟩
  · rintro ⟨j, y, h_coset⟩
    -- `g = y x_j k⁻¹` with `k = g⁻¹ y x_j` in the level.
    have h_mem : g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 := coset_eq_mk_iff.mp h_coset
    simpa [mul_assoc, ratConj] using
      j.isSignedFrame_frame.mul y (inv_mem (mem_GU_of_mem_levelGU h_mem))

/-- The orbit under `GL n E` of the marked triple `(x_j K, y⁻¹, μ)`. A triple is a coset of
`levelGU n 𝔑`, an element of `GL n E` and an index in `n`; `γ` sends `(x K, z, μ)` to
`(γ x K, γ z γ⁻¹, μ)`. -/
def orbit : DefiniteClass n 𝔑 × GL n E × n →
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  fun (j, y, μ) ↦ ⟦(QuotientGroup.mk j.frame, y⁻¹, μ)⟧

/-- At a neat level distinct triples `(j, y, μ)` give distinct orbits `orbit (j, y, μ)`. -/
lemma orbit_injective (hN : IsNeat n 𝔑) : (orbit (n := n) (𝔑 := 𝔑)).Injective := by
  rintro ⟨i, y, μ⟩ ⟨j, z, ν⟩ h_orbit
  -- `hγ` says `γ • (x_j K, z⁻¹, ν) = (x_i K, y⁻¹, μ)`.
  obtain ⟨γ, hγ⟩ := Quotient.exact h_orbit
  -- `γ` moves `x_j K` to `x_i K`, so `i = j` and `γ = 1`.
  have h_coset : j.coset γ = i.coset 1 := (congrArg Prod.fst hγ).trans (by simp [coset])
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_coset_eq hN h_coset
  have h_marks : (1 * z⁻¹ * 1⁻¹, ν) = (y⁻¹, μ) := congrArg Prod.snd hγ
  obtain ⟨rfl, rfl⟩ : z = y ∧ ν = μ := by simpa using h_marks
  rfl

variable (a : heckeAlgebra n ℂ 𝔑) (w : Polynomial E → n → ℂ)

/-- The definite term of the orbit of `(x_j K, y⁻¹, μ)`: the coefficient of `a` at `x_j⁻¹ y x_j K`
times the weight `w` at the characteristic polynomial of `y⁻¹` and `μ`. -/
lemma countTerm_orbit (j : DefiniteClass n 𝔑) (y : GL n E) (μ : n) :
    countTerm False a w (orbit (j, y, μ)) =
      heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * w (y⁻¹).val.charpoly μ := by
  simp [orbit, countTerm_mk, eigenReflection, j.isSignedFrame_frame, mul_assoc]

/-- An orbit with a nonzero definite term is the orbit of some `(x_j K, y⁻¹, μ)`. -/
lemma support_countTerm_subset_range_orbit : (countTerm False a w).support ⊆ range orbit := by
  rintro ⟨⟨x⟩, y, μ⟩ (h_ne : countTerm False a w ⟦(QuotientGroup.mk x, y, μ)⟧ ≠ 0)
  have hx : IsSignedFrame x 1 := by
    by_contra hx
    simp [countTerm_mk, eigenReflection, hx] at h_ne
  -- If `x K = γ x_j K`, then `γ⁻¹` moves the triple to one with first entry `x_j K`.
  obtain ⟨j, γ, h_coset⟩ := (isSignedFrame_one_iff (𝔑 := 𝔑) x).mp hx
  have h_mem : (toFinGL γ⁻¹ * x)⁻¹ * j.frame ∈ levelGU n 𝔑 := by
    simpa [mul_assoc] using coset_eq_mk_iff.mp h_coset
  exact ⟨(j, (γ⁻¹ * y * γ)⁻¹, μ), sound ⟨γ⁻¹, Prod.ext (QuotientGroup.eq.mpr h_mem) rfl⟩⟩

end DefiniteClass

open _root_.GRHReadable.New.Variety.DefiniteClass

/-- At a neat level only finitely many orbits of triples have a nonzero definite term
`countTerm False a w` (the flag `False` selects the orbits whose frame is definite). -/
lemma finite_support_countTerm_definite (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑)
    (w : Polynomial E → n → ℂ) : (countTerm False a w).support.Finite := by
  have h_finite_classes : Finite (DefiniteClass n 𝔑) := finite_definiteClass hN
  -- For each `j` the cosets `x_j⁻¹ y x_j K` are distinct, so only finitely many of them lie in the
  -- finite support of `heckeCosetFn a`.
  have h_fibre (j : DefiniteClass n 𝔑) :
      {y : GL n E | heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) ≠ 0}.Finite := by
    refine (heckeCosetFn a).hasFiniteSupport.preimage fun y _ z _ hyz ↦ ?_
    have h_coset : j.coset y = j.coset z :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hyz)
    exact (eq_and_eq_of_coset_eq hN h_coset).right
  have h_triples : (orbit ⁻¹' (countTerm False a w).support).Finite := by
    refine (finite_iUnion fun j ↦ ((h_fibre j).prod finite_univ).image (Prod.mk j)).subset ?_
    rintro ⟨j, y, μ⟩ h_ne
    rw [mem_preimage, Function.mem_support, countTerm_orbit] at h_ne
    exact mem_iUnion.mpr ⟨j, (y, μ), ⟨left_ne_zero_of_mul h_ne, mem_univ μ⟩, rfl⟩
  exact finite_of_finite_preimage h_triples (support_countTerm_subset_range_orbit a w)

variable [Module.Finite ℂ W]

/-- Let `ξ` be a representation of `GL_n(E)` on a finite-dimensional complex space `W`, and let the
level `𝔑` be neat (`hN`). The definite forms are the functions `φ : GL_n(𝔸f E) → W` with
`φ(yx) = ξ(y) φ(x)` for `y ∈ GL_n(E)`, which vanish off definite frames and are right-invariant
under `K = levelGU n 𝔑`. This space is finite-dimensional, and the trace on it of a Hecke element
`a` acting by right translation equals `∑_j ∑_{y ∈ GL_n(E)} f_a(x_j⁻¹ y x_j) · tr ξ(y)`. In this sum
`j` runs over the definite classes in `GL_n(E) \ GL_n(𝔸f E) / K` with chosen representatives
`x_j = j.frame`, and `f_a = heckeCosetFn a` is the function `∑ a_g 1_{gK}` for `a = ∑ a_g [g]`. -/
lemma finite_definiteForms_and_trace_eq_finsum_definiteClass (hN : IsNeat n 𝔑)
    (a : heckeAlgebra n ℂ 𝔑) :
    Module.Finite ℂ (definiteForms 𝔑 ξ) ∧
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W := by
  classical
  -- This is `trace_eq_weighted_sum` with all weights equal to `1`: a definite frame `g` lies in
  -- exactly one coset `y x_j K`, and any other `g` lies in none.
  have h_finite_classes : Finite (DefiniteClass n 𝔑) := finite_definiteClass hN
  have h_fintype_classes : Fintype (DefiniteClass n 𝔑) := .ofFinite _
  have h_finite (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) :
      {y : GL n E | j.coset y = QuotientGroup.mk g}.Finite :=
    Set.Subsingleton.finite fun y hy z hz ↦ (eq_and_eq_of_coset_eq hN (hy.trans hz.symm)).right
  let S (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) : Finset (GL n E) := (h_finite j g).toFinset
  have h_mem_S (j : DefiniteClass n 𝔑) (g : GL n (𝔸f E)) (y : GL n E) :
      y ∈ S j g ↔ g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 := by
    simp [S, coset_eq_mk_iff]
  have h_S_eq_empty (g : GL n (𝔸f E)) (hg : ¬IsSignedFrame g 1) (j : DefiniteClass n 𝔑) :
      S j g = ∅ := by
    ext y
    simpa [S] using fun h_coset ↦ hg ((isSignedFrame_one_iff g).mpr ⟨j, y, h_coset⟩)
  have h_count (g : GL n (𝔸f E)) (hg : IsSignedFrame g 1) :
      ∑ j : DefiniteClass n 𝔑, (1 : ℂ) * (S j g).card = 1 := by
    obtain ⟨i, y, h_coset⟩ := (isSignedFrame_one_iff (𝔑 := 𝔑) g).mp hg
    have h_mem (j : DefiniteClass n 𝔑) (z : GL n E) : z ∈ S j g ↔ j = i ∧ z = y := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred, ← h_coset]
      exact ⟨eq_and_eq_of_coset_eq hN, fun ⟨hj, hz⟩ ↦ by rw [hj, hz]⟩
    have h_S (j : DefiniteClass n 𝔑) : S j g = if j = i then {y} else ∅ := by
      ext z
      by_cases hj : j = i <;> simp [h_mem, hj]
    simp [h_S, apply_ite Finset.card]
  -- The representatives are the frames `x_j`; the twists `σ` and `s` are identities.
  let σ : GL n (𝔸f E) ≃* GL n (𝔸f E) := 1
  have h_weighted : Module.Finite ℂ (definiteForms 𝔑 ξ) ∧
      (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
        ∑ j : DefiniteClass n 𝔑, 1 * ∑ᶠ y : GL n E, cosetFn (levelGU n 𝔑) a.val
          (j.frame⁻¹ * σ (toFinGL y) * σ j.frame) * (1 * ξ y).trace ℂ W :=
    trace_eq_weighted_sum (definiteForms 𝔑 ξ).subtype (subtype_injective _) (range_subtype _)
      frame (fun _ ↦ 1) S h_mem_S h_S_eq_empty (fun g hg ↦ h_count g (not_not.mp hg)) σ rfl
      fun _ ↦ rfl
  rw [finsum_eq_sum_of_fintype]
  simpa [σ] using h_weighted

/-- At a neat level the space of definite forms with values in `ξ` is finite-dimensional. -/
lemma finite_definiteForms (hN : IsNeat n 𝔑) : Module.Finite ℂ (definiteForms 𝔑 ξ) :=
  (finite_definiteForms_and_trace_eq_finsum_definiteClass ξ hN 1).left

/-- At a neat level the trace of a Hecke element `a` on the definite forms is the sum, over the
definite classes `j` and the rational matrices `y`, of `heckeCosetFn a` (the function `∑ a_g [gK]`
of `a` on cosets) at `x_j⁻¹ y x_j`, where `x_j = j.frame` is the frame of `j`, times `tr (ξ y)`. -/
lemma trace_definiteForms_eq_finsum_definiteClass (hN : IsNeat n 𝔑) (a : heckeAlgebra n ℂ 𝔑) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E),
        heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W :=
  (finite_definiteForms_and_trace_eq_finsum_definiteClass ξ hN a).right

end New.Variety

end DefiniteTrace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.MarkedDefiniteSums
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# For a function with a cuspidal type at one place, marked and definite orbit sums agree

* `New.Variety.finsum_orbits_eq_zero_of_free_of_blocks`: a sum over orbits vanishes if it vanishes
  on each block of a partition that the group permutes, with finite support there, and the
  stabiliser of each point where it is non-zero is trivial.
* `New.Variety.finsum_markedTerm_eq_finsum_definiteTerm`: the marked and the definite sums agree for
  every weight; `New.Variety.finsum_countTerm_marked_eq_definite` says this in terms of `countTerm`.

Idea: both sums run over the classes of triples `(xK, y, μ)` under `GL n E`. Classes with
irreducible characteristic polynomial are matched by a change of signs. For a reducible one, an
idempotent at the split place gives a unipotent group, whose orbits cut the triples into blocks;
translation along it multiplies the terms by a value of the character that is not 1, so they sum to
zero on each block.

Notions from other files:
* `New.Variety.MarkedTriple`: triples `(xK, y, μ)` of an adelic coset, an element `y` of `GL n E`
  and an index `μ` of an eigenvalue of `y`.
* `New.Variety.countTerm`: the term `f(x⁻¹ y⁻¹ x K) * u(charpoly y, μ)` of the class of
  `(xK, y, μ)` if `IsSignedFrame x (eigenReflection ε y μ)` holds (the sign condition), else `0`;
  `ε = True` gives the marked count and `ε = False` the definite count.
* `New.Variety.conjAtSplit`: places an element of `GL n` over the completion at a split place `w₀`
  in the adelic similitude group; `New.Variety.dualComponent` is a left inverse.
* `New.Variety.IsRegularHecke`: `f(x⁻¹ y⁻¹ x K) ≠ 0` forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsCuspidalType`: for every idempotent matrix `e ≠ 0, 1`, the character `χ` is
  non-trivial on the elements of `J` in the unipotent group `1 + e M_n (1 - e)`.

## Relation to the literature

Known result: Simple trace formula on a definite group, with vanishing non-elliptic terms. This
file proves the comparison of orbit sums that is used, for unitary similitudes at a neat level, with
Haar integrals replaced by finite sums over cosets. The non-elliptic terms cancel for a regular test
function with a cuspidal type at one split place; the elliptic terms match for n odd.
Source: Dummigan, A simple trace formula for algebraic modular forms, Exp. Math. 22 (2013); Arthur
and Clozel, Simple algebras, base change and the advanced theory of the trace formula (1989), ch. 1
§2, after Deligne and Kazhdan.
-/

open _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.MulAction _root_.Pointwise _root_.Multiplicative

noncomputable section

namespace New.Variety

/-! ### Sums over blocks and cosets -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. An orbit `a` meets the block of `s` if
and only if the block of the chosen point of `a` is a translate of the block of `s`. -/
lemma mem_image_block_iff {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) (s : X) (a : orbitRel.Quotient Γ X) :
    a ∈ Quotient.mk (orbitRel Γ X) '' π s ↔ π a.out ∈ orbit Γ (π s) := by
  rw [mem_orbit_symm]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Γ, z • (⟦p⟧ : orbitRel.Quotient Γ X).out = p :=
      mem_orbit_symm.1 (Quotient.mk_out (s := orbitRel Γ X) p)
    exact ⟨z, by simpa only [← h_smul, hz] using (h_block p s).1 hp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z • a.out, (h_block _ s).2 ((h_smul z _).trans hz), by simp⟩

end Orbits

section Cosets

variable {M X : Type*} [Group M] {L : Subgroup M} {r : M → X} {F : X → ℂ}

/-- Let the fibres of `r` be the cosets of `L`. If translation by `a` multiplies `F ∘ r` by a
constant other than `1`, the sum of `F` over the image of `r` is zero. -/
lemma finsum_mem_range_eq_zero_of_translate (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L)
    {a : M} {c : ℂ} (hc : c ≠ 1) (h_translate : ∀ m : M, F (r (a * m)) = c * F (r m)) :
    ∑ᶠ p ∈ range r, F p = 0 := by
  let r' : M ⧸ L → X :=
    Quotient.lift r fun m m' h ↦ (hr m m').2 (QuotientGroup.leftRel_apply.1 h)
  have h_inj : Injective r' :=
    Quotient.ind₂ fun m m' h ↦ QuotientGroup.eq.2 ((hr m m').1 h)
  have h_sum : c * ∑ᶠ q : M ⧸ L, F (r' q) = ∑ᶠ q : M ⧸ L, F (r' q) := by
    rw [mul_finsum]
    exact finsum_eq_of_bijective (toPerm a) (toPerm a).bijective
      (Quotient.ind fun m ↦ (h_translate m).symm)
  rw [show range r = range r' from QuotientGroup.mk_surjective.range_comp r',
    finsum_mem_range h_inj]
  exact eq_zero_of_mul_eq_self_left hc h_sum

/-- Let the fibres of `r` be the cosets of an open subgroup `L`. If every point of the image of `r`
where `F` is not zero comes from a compact set `C`, there are finitely many such points. -/
lemma finite_range_inter_support [TopologicalSpace M] [IsTopologicalGroup M]
    (hL : IsOpen (L : Set M)) (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) {C : Set M}
    (hC : IsCompact C) (h_supp : ∀ m : M, F (r m) ≠ 0 → ∃ m' ∈ C, r m' = r m) :
    (range r ∩ {p : X | F p ≠ 0}).Finite := by
  let r' : M ⧸ L → X :=
    Quotient.lift r fun m m' h ↦ (hr m m').2 (QuotientGroup.leftRel_apply.1 h)
  refine ((finite_quotient_image_of_isCompact hL hC).image r').subset ?_
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  obtain ⟨m', hm', h_eq⟩ := h_supp m hm
  exact ⟨m', ⟨m', hm', rfl⟩, h_eq⟩

end Cosets

/-! ### An idempotent that is a polynomial in the element, and its radical -/

section Splitting

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Every polynomial `P` over a field has an idempotent `p` modulo `P` such that, if `P` is
separable, not irreducible and not a unit, neither `p` nor `1 - p` is coprime to `P`. -/
lemma exists_idempotent_mod (P : F[X]) :
    ∃ p : F[X], P ∣ p * p - p ∧
      (P.Separable → ¬Irreducible P → ¬IsUnit P → ¬IsCoprime P (1 - p) ∧ ¬IsCoprime P p) := by
  by_cases hP : P.Separable ∧ ¬Irreducible P ∧ ¬IsUnit P
  · -- Factor `P = A * B` into coprime non-units, `u * A + v * B = 1`, and take `p = u * A`.
    obtain ⟨h_sep, h_red, h_unit⟩ := hP
    obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B : F[X], ¬IsUnit A ∧ ¬IsUnit B ∧ P = A * B :=
      (irreducible_or_factor h_unit).resolve_left h_red
    obtain ⟨u, v, huv⟩ : IsCoprime A B := h_sep.isCoprime
    have h_dvd : A * B ∣ u * A * (u * A) - u * A := ⟨-u * v, by linear_combination u * A * huv⟩
    have h_one_sub : ¬IsCoprime (A * B) (1 - u * A) := fun h ↦ by
      rw [← huv, add_sub_cancel_left] at h
      exact hB (isCoprime_self.1 h.of_mul_left_right.of_mul_right_right)
    have h_self : ¬IsCoprime (A * B) (u * A) := fun h ↦
      hA (isCoprime_self.1 h.of_mul_left_left.of_mul_right_right)
    exact ⟨u * A, h_dvd, fun _ _ _ ↦ ⟨h_one_sub, h_self⟩⟩
  · exact ⟨0, by simp, fun h_sep h_red h_unit ↦ absurd ⟨h_sep, h_red, h_unit⟩ hP⟩

/-- A fixed choice of the idempotent modulo `P` of `exists_idempotent_mod`. -/
def splittingPoly (P : F[X]) : F[X] := (exists_idempotent_mod P).choose

/-- The idempotent `p(g)`, where `p` is the chosen idempotent modulo the characteristic polynomial
of `g`. -/
def splittingIdempotent (g : GL n F) : Matrix n n F := aeval g.val (splittingPoly g.val.charpoly)

/-- The matrix `splittingIdempotent g = p(g)` is idempotent, by the Cayley-Hamilton theorem. -/
lemma isIdempotentElem_splittingIdempotent (g : GL n F) :
    IsIdempotentElem (splittingIdempotent g) := by
  have h_dvd := aeval_dvd g.1 (exists_idempotent_mod g.1.charpoly).choose_spec.1
  rwa [aeval_self_charpoly, zero_dvd_iff, map_sub, map_mul, sub_eq_zero] at h_dvd

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is neither `0` nor `1`. -/
lemma splittingIdempotent_ne_zero_and_ne_one [Nonempty n] {g : GL n F}
    (h_sep : g.val.charpoly.Separable) (h_red : ¬Irreducible g.val.charpoly) :
    splittingIdempotent g ≠ 0 ∧ splittingIdempotent g ≠ 1 := by
  have h_unit : ¬IsUnit g.1.charpoly := not_isUnit_of_natDegree_pos _ (by simp [Fintype.card_pos])
  obtain ⟨h_one_sub, h_self⟩ : ¬IsCoprime g.1.charpoly (1 - splittingPoly g.1.charpoly) ∧
      ¬IsCoprime g.1.charpoly (splittingPoly g.1.charpoly) :=
    (exists_idempotent_mod g.1.charpoly).choose_spec.2 h_sep h_red h_unit
  rw [splittingIdempotent]
  exact ⟨fun h ↦ h_one_sub (isUnit_aeval_iff_isCoprime.1 (by simp [h])),
    fun h ↦ h_self (isUnit_aeval_iff_isCoprime.1 (by simp [h]))⟩

lemma aeval_units_conj (b g : GL n F) (p : F[X]) :
    aeval (b⁻¹ * g * b).val p = b⁻¹.val * aeval g.val p * b.val := by
  have h_semiconj : b.1 * (b⁻¹ * g * b).1 = g.1 * b.1 := by simp [← mul_assoc]
  rw [mul_assoc b⁻¹.1, ← aeval_semiconj h_semiconj p, Units.inv_mul_cancel_left]

/-- Conjugating `g` conjugates its idempotent. -/
lemma splittingIdempotent_conj (b g : GL n F) :
    splittingIdempotent (b⁻¹ * g * b) = b⁻¹.val * splittingIdempotent g * b.val := by
  rw [splittingIdempotent, aeval_units_conj, Units.val_mul, Units.val_mul, coe_units_inv,
    charpoly_units_conj', splittingIdempotent]

/-- The parametrisation `Y ↦ 1 + e Y (1 - e)` of the unipotent radical attached to the idempotent
`e = splittingIdempotent g`. Its range is called the radical of `g`. -/
def splittingRadical (g : GL n F) : Multiplicative (Matrix n n F) →* GL n F :=
  radicalHom (isIdempotentElem_splittingIdempotent g)

/-- Conjugating `g` conjugates its radical: if `a` lies in the radical of `g`, then `b⁻¹ a b` lies
in the radical of `b⁻¹ g b`. -/
lemma mem_range_splittingRadical_conj {b g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    b⁻¹ * a * b ∈ (splittingRadical (b⁻¹ * g * b)).range := by
  obtain ⟨Y, rfl⟩ := ha
  refine ⟨ofAdd (b⁻¹.1 * Y.toAdd * b.1), Units.ext ?_⟩
  simp only [splittingRadical, Units.val_mul, coe_radicalHom, splittingIdempotent_conj, toAdd_ofAdd]
  simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]

/-- An element `a` of the radical of `g` is recovered from the conjugate `a⁻¹ g a`: its parameter
can be taken to be `p(a⁻¹ g a)`, for the polynomial `p` that gives the idempotent of `g`. -/
lemma splittingRadical_aeval_conj {g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    splittingRadical g (ofAdd (aeval (a⁻¹ * g * a).val (splittingPoly g.val.charpoly))) = a := by
  obtain ⟨Y, hY⟩ := ha
  have he : IsIdempotentElem (splittingIdempotent g) := isIdempotentElem_splittingIdempotent g
  set e : Matrix n n F := splittingIdempotent g
  have h_coe : a.val = 1 + e * Y.toAdd * (1 - e) := by rw [← hY, splittingRadical, coe_radicalHom]
  have h_fix : a⁻¹.val * e = e := by rw [← hY, ← map_inv, splittingRadical,
    coe_radicalHom_mul_idempotent]
  have h_aeval : aeval (a⁻¹ * g * a).val (splittingPoly g.val.charpoly) = e * a.val := by
    rw [aeval_units_conj, ← splittingIdempotent, h_fix]
  -- As `a⁻¹ e = e`, the parameter of the left side is `e a`, and `e (e a) (1 - e) = e Y (1 - e)`.
  have h_param : e * (e * a.val) * (1 - e) = e * Y.toAdd * (1 - e) := by
    simp [h_coe, mul_add, add_mul, mul_assoc, he.mul_self_mul, he.one_sub.eq, he.mul_one_sub_self]
  exact Units.ext (by rw [h_aeval, splittingRadical, coe_radicalHom, toAdd_ofAdd, h_param, h_coe])

/-- A translate `j g` of `g` by an element `j` of its radical is conjugate to `g` under the
radical. -/
lemma exists_splittingRadical_conj {g j : GL n F} (hj : j ∈ (splittingRadical g).range) :
    ∃ D : Multiplicative (Matrix n n F),
      (splittingRadical g D)⁻¹ * g * splittingRadical g D = j * g := by
  -- With `x = j g` and `p(g)` the idempotent of `g`, the parameter `D = p(x) - p(g)` works, by
  -- `semiconjBy_radicalHom_aeval_sub` for the factorisation `x = j g 1`.
  obtain ⟨Y, rfl⟩ := hj
  have he : IsIdempotentElem (splittingIdempotent g) := isIdempotentElem_splittingIdempotent g
  set p : F[X] := splittingPoly g.1.charpoly
  set x : GL n F := splittingRadical g Y * g
  set D : Multiplicative (Matrix n n F) := ofAdd (aeval x.1 p - aeval g.1 p)
  have h_semiconj : SemiconjBy (splittingRadical g D) x g :=
    semiconjBy_radicalHom_aeval_sub he (h_range := he.eq) (h_fix := he.eq) Y 1
      (by simp [x, splittingRadical])
  exact ⟨D, by rw [mul_assoc, ← h_semiconj.eq, inv_mul_cancel_left]⟩

/-- Conjugating `g` by an element `b` of its radical does not change the radical, as this group is
commutative. -/
lemma range_splittingRadical_conj_self {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
    (splittingRadical (b⁻¹ * g * b)).range = (splittingRadical g).range := by
  have h_le {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
      (splittingRadical g).range ≤ (splittingRadical (b⁻¹ * g * b)).range := by
    intro a ha
    have h_comm : Commute a b := by
      obtain ⟨Y, rfl⟩ := ha
      obtain ⟨Z, rfl⟩ := hb
      exact (Commute.all Y Z).map (splittingRadical g)
    have h_fix : b⁻¹ * a * b = a := by rw [mul_assoc, h_comm.eq, inv_mul_cancel_left]
    simpa only [h_fix] using mem_range_splittingRadical_conj (b := b) ha
  -- For the other inclusion, conjugate back by `b⁻¹`, which lies in the radical of `b⁻¹ * g * b`.
  have h_back : b⁻¹⁻¹ * (b⁻¹ * g * b) * b⁻¹ = g := by group
  exact le_antisymm (by simpa only [h_back] using h_le (inv_mem (h_le hb hb))) (h_le hb)

end Splitting

/-- If the characteristic polynomial of `g` is separable and reducible, a cuspidal type `(J, χ)`
has an element `j` in the radical of `g` with `χ j ≠ 1`. -/
lemma IsCuspidalType.exists_mem_range_splittingRadical {F : Type*} {n : Type} [Field F]
    [Fintype n] [DecidableEq n] [Nonempty n] {J : Subgroup (GL n F)} {χ : J →* ℂ}
    (hχ : IsCuspidalType J χ) {g : GL n F} (h_sep : g.1.charpoly.Separable)
    (h_red : ¬Irreducible g.1.charpoly) :
    ∃ j : J, j.1 ∈ (splittingRadical g).range ∧ χ j ≠ 1 := by
  obtain ⟨h_ne_zero, h_ne_one⟩ := splittingIdempotent_ne_zero_and_ne_one h_sep h_red
  obtain ⟨j, Y, hj, hχj⟩ : ∃ (j : J) (Y : Matrix n n F),
      1 + splittingIdempotent g * Y * (1 - splittingIdempotent g) = j.1 ∧ χ j ≠ 1 :=
    hχ _ (isIdempotentElem_splittingIdempotent g) h_ne_zero h_ne_one
  exact ⟨j, ⟨ofAdd Y, Units.ext hj⟩, hχj⟩

/-! ### The blocks of triples -/

section Blocks

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {K : Subgroup (GL n (𝔸f E))}
  (w₀ : SplitFinPlace E)

variable (K) in
/-- The triple `(xK, y, μ)`. -/
def markedTriple (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : MarkedTriple K n := (↑x, y, μ)

/-- A triple `p = (q, y, μ)` is the triple of the chosen representative of its coset `q`. -/
lemma markedTriple_out (p : MarkedTriple K n) : markedTriple K p.1.out p.2.1 p.2.2 = p :=
  Prod.ext (QuotientGroup.out_eq' p.1) rfl

/-- The triples `(xK, y, μ)` and `(x'K, y', μ)` are equal if and only if `xK = x'K` and `y = y'`. -/
lemma markedTriple_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} {μ : n} :
    markedTriple K x y μ = markedTriple K x' y' μ ↔ x⁻¹ * x' ∈ K ∧ y = y' := by
  simp [markedTriple, MarkedTriple, QuotientGroup.eq]

/-- An element `z` of `GL n E` sends `(xK, y, μ)` to `(z x K, z y z⁻¹, μ)`. -/
lemma smul_markedTriple (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • markedTriple K x y μ = markedTriple K (toFinGL z * x) (z * y * z⁻¹) μ := rfl

/-- Moving the frame `x` to `x k` conjugates `invAutInFrame y x = x⁻¹ y⁻¹ x` by `k`. -/
lemma invAutInFrame_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    invAutInFrame y (x * k) = k⁻¹ * invAutInFrame y x * k := by
  simp [invAutInFrame, mul_assoc]

/-- The element `invAutInFrame y x = x⁻¹ y⁻¹ x` does not change under `(y, x) ↦ (z y z⁻¹, z x)`. -/
lemma invAutInFrame_conj (z y : GL n E) (x : GL n (𝔸f E)) :
    invAutInFrame (z * y * z⁻¹) (toFinGL z * x) = invAutInFrame y x := by
  simp [invAutInFrame, mul_assoc]

/-- The automorphism `y` in the frame `x` at the split place `w₀`: the inverse transpose of the
component of `x⁻¹ y⁻¹ x` at `w₀`. -/
def localAut (y : GL n E) (x : GL n (𝔸f E)) : GL n (LocField w₀.1) :=
  dualComponent w₀ (invAutInFrame y x)

/-- Moving the frame `x` to `x k` conjugates `localAut w₀ y x` by the inverse transpose of the
component of `k` at `w₀`. -/
lemma localAut_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    localAut w₀ y (x * k) = (dualComponent w₀ k)⁻¹ * localAut w₀ y x * dualComponent w₀ k := by
  simp [localAut, invAutInFrame_mul]

/-- Moving the frame `x` by an element `a` placed at `w₀` conjugates `localAut w₀ y x` by `a`. -/
lemma localAut_mul_conjAtSplit (y : GL n E) (x : GL n (𝔸f E)) (a : GL n (LocField w₀.1)) :
    localAut w₀ y (x * conjAtSplit w₀ a) = a⁻¹ * localAut w₀ y x * a := by
  rw [localAut_mul, dualComponent_conjAtSplit]

/-- The matrix of `dualComponent w₀ a` is the transpose of the component of `a⁻¹` at `w₀`. -/
lemma coe_dualComponent (a : GL n (𝔸f E)) :
    (dualComponent w₀ a).val = (a⁻¹.val.map (evalAt w₀.1))ᵀ := rfl

/-- The characteristic polynomial of `localAut w₀ y x` is that of `y`, read in the completion of
`E` at `w₀`. -/
lemma charpoly_localAut (y : GL n E) (x : GL n (𝔸f E)) :
    (localAut w₀ y x).val.charpoly =
      y.val.charpoly.map ((evalAt w₀.1).comp (algebraMap E (𝔸f E))) := by
  have h_inv : (invAutInFrame y x)⁻¹ = x⁻¹ * toFinGL y * x := by simp [invAutInFrame, mul_assoc]
  have h_conj :
      (x⁻¹ * toFinGL y * x).val.charpoly = y.val.charpoly.map (algebraMap E (𝔸f E)) := by
    rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', ← charpoly_map]
    rfl
  rw [localAut, coe_dualComponent, charpoly_transpose, charpoly_map, h_inv, h_conj,
    Polynomial.map_map]

variable (K) in
/-- The block of `(xK, y, μ)`: the triples `(x a K, y, μ)`, where `a` runs over the radical of
`localAut w₀ y x`, placed at `w₀`. -/
def tripleBlock (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : Set (MarkedTriple K n) :=
  range fun Y : Multiplicative (Matrix n n (LocField w₀.1)) ↦
    markedTriple K (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

/-- The points of the block of `(xK, y, μ)` are the triples `(x a K, y, μ)` with `a` in the radical
of `localAut w₀ y x`. -/
lemma mem_tripleBlock {x : GL n (𝔸f E)} {y : GL n E} {μ : n} {p : MarkedTriple K n} :
    p ∈ tripleBlock K w₀ x y μ ↔ ∃ a ∈ (splittingRadical (localAut w₀ y x)).range,
      markedTriple K (x * conjAtSplit w₀ a) y μ = p := by
  simp [tripleBlock]

/-- If `K` consists of unitary similitudes, the block of `(xK, y, μ)` does not depend on the
representative `x` of the coset `xK`. -/
lemma tripleBlock_mul_of_mem (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {k : GL n (𝔸f E)} (hk : k ∈ K) : tripleBlock K w₀ (x * k) y μ = tripleBlock K w₀ x y μ := by
  -- One inclusion suffices, for `x`, `k` and for `x * k`, `k⁻¹`.
  suffices h_subset : ∀ (x k : GL n (𝔸f E)), k ∈ K →
      tripleBlock K w₀ x y μ ⊆ tripleBlock K w₀ (x * k) y μ by
    refine subset_antisymm ?_ (h_subset x k hk)
    simpa only [mul_inv_cancel_right] using h_subset (x * k) k⁻¹ (inv_mem hk)
  intro x k hk p hp
  obtain ⟨a, ha, rfl⟩ := (mem_tripleBlock w₀).1 hp
  set b : GL n (LocField w₀.1) := dualComponent w₀ k with hb
  have h_mem : b⁻¹ * a * b ∈ (splittingRadical (localAut w₀ y (x * k))).range := by
    simpa only [localAut_mul] using mem_range_splittingRadical_conj ha
  have h_conj : k * conjAtSplit w₀ (b⁻¹ * a * b) * k⁻¹ = conjAtSplit w₀ a := by
    rw [conj_conjAtSplit (hK hk), ← hb]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  refine (mem_tripleBlock w₀).2 ⟨b⁻¹ * a * b, h_mem, markedTriple_eq_iff.2 ⟨?_, rfl⟩⟩
  rw [← h_conj]
  simpa only [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] using inv_mem hk

/-- All points of a block have the same block: for `b` in the radical of `localAut w₀ y x`, the
triples `(x b K, y, μ)` and `(xK, y, μ)` have the same block. -/
lemma tripleBlock_mul_conjAtSplit (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {b : GL n (LocField w₀.1)} (hb : b ∈ (splittingRadical (localAut w₀ y x)).range) :
    tripleBlock K w₀ (x * conjAtSplit w₀ b) y μ = tripleBlock K w₀ x y μ := by
  -- Both blocks have the same radical, which contains `b`; so `a ↦ b * a` is a change of parameter.
  ext p
  rw [mem_tripleBlock, mem_tripleBlock, localAut_mul_conjAtSplit,
    range_splittingRadical_conj_self hb]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨b * a, mul_mem hb ha, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨b⁻¹ * a, mul_mem (inv_mem hb) ha, by rw [mul_assoc, ← map_mul, mul_inv_cancel_left]⟩

/-- An element `z` of `GL n E` carries the block of `(xK, y, μ)` to the block of
`(z x K, z y z⁻¹, μ)`. -/
lemma smul_tripleBlock (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • tripleBlock K w₀ x y μ = tripleBlock K w₀ (toFinGL z * x) (z * y * z⁻¹) μ := by
  simp only [tripleBlock, smul_set_range, smul_markedTriple, localAut, invAutInFrame_conj,
    mul_assoc (toFinGL z)]

/-- The block of a triple `p = (q, y, μ)`, read at the chosen representative of the coset `q`. -/
def blockOf (p : MarkedTriple K n) : Set (MarkedTriple K n) :=
  tripleBlock K w₀ p.1.out p.2.1 p.2.2

/-- If `K` consists of unitary similitudes, the block of `(xK, y, μ)` can be read at `x`. -/
lemma blockOf_markedTriple (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    blockOf w₀ (markedTriple K x y μ) = tripleBlock K w₀ x y μ := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  change tripleBlock K w₀ (x : GL n (𝔸f E) ⧸ K).out y μ = tripleBlock K w₀ x y μ
  rw [hk, tripleBlock_mul_of_mem w₀ hK x y μ k.2]

lemma mem_blockOf_self (p : MarkedTriple K n) : p ∈ blockOf w₀ p :=
  (mem_tripleBlock w₀).2 ⟨1, one_mem _, by rw [map_one, mul_one, markedTriple_out]⟩

/-- If `K` consists of unitary similitudes, then for `p` in the block of `q` the block of `z • p` is
the translate by `z` of the block of `q`. -/
lemma blockOf_smul (hK : K ≤ GU E n) (z : GL n E) {p q : MarkedTriple K n}
    (hp : p ∈ blockOf w₀ q) : blockOf w₀ (z • p) = z • blockOf w₀ q := by
  obtain ⟨a, ha, rfl⟩ := (mem_tripleBlock w₀).1 hp
  rw [smul_markedTriple, blockOf_markedTriple w₀ hK, ← smul_tripleBlock,
    tripleBlock_mul_conjAtSplit (hb := ha), blockOf]

end Blocks

/-! ### The classes with reducible polynomial -/

section Reducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  {f : heckeAlgebra n ℂ 𝔑} {w₀ : SplitFinPlace E} {ε : Prop} {u : E[X] → n → ℂ} {x : GL n (𝔸f E)}
  {y : GL n E} {μ : n}

/-- If the level `𝔑` is neat (it is non-zero, and an automorphism of a signed frame that lies in the
level is trivial), a triple `(xK, y, μ)` with `K = levelGU n 𝔑` whose frame `x` satisfies the sign
condition `h_sign` has trivial stabiliser in `GL n E`. -/
lemma stabilizer_markedTriple (hN : IsNeat n 𝔑)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    stabilizer (GL n E) (markedTriple (levelGU n 𝔑) x y μ) = ⊥ := by
  refine eq_bot_iff.2 fun z hz ↦ ?_
  rw [mem_stabilizer_iff, smul_markedTriple, eq_comm, markedTriple_eq_iff] at hz
  obtain ⟨h_level, h_comm : y = z * y * z⁻¹⟩ := hz
  have h_mem : x⁻¹ * toFinGL z * x ∈ levelGU n 𝔑 := by rwa [mul_assoc]
  have h_fix : ratConj z (eigenReflection ε y μ) = eigenReflection ε y μ := by
    rw [ratConj_eigenReflection, ← h_comm]
  exact hN.2 h_sign h_mem h_fix

/-- Let the Hecke function `f` have type `(J, χ)` at `w₀`: it sends vectors of level `𝔑` to
`χ`-eigenvectors of `J`. Then left translation by `j ∈ J`, placed at `w₀`, multiplies the function
`heckeCosetFn f` on cosets of the level by `χ j⁻¹`. -/
lemma heckeCosetFn_conjAtSplit_mul {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (j : J) (t : GL n (𝔸f E)) :
    heckeCosetFn f (conjAtSplit w₀ j * t : GL n (𝔸f E)) = χ j⁻¹ * heckeCosetFn f t := by
  -- The values of `heckeCosetFn f` are the coefficients of `v`, the image under `f` of the trivial
  -- coset, which is a vector of level `levelGU n 𝔑`; evaluate the eigenvector equation at `t`.
  let π := Representation.ofMulAction ℂ (GL n (𝔸f E)) (GL n (𝔸f E) ⧸ levelGU n 𝔑)
  let v : MonoidAlgebra ℂ (GL n (𝔸f E) ⧸ levelGU n 𝔑) :=
    π.asAlgebraHom f (MonoidAlgebra.single (QuotientGroup.mk 1) 1)
  have h_eigen : π (conjAtSplit w₀ j.val⁻¹) v = χ j⁻¹ • v := hJ single_one_mem_levelSpace j⁻¹
  rw [show heckeCosetFn f = v.coeff from rfl]
  calc _ = v.coeff ((conjAtSplit w₀ j.val⁻¹)⁻¹ • (t : GL n (𝔸f E) ⧸ levelGU n 𝔑)) := by
        rw [map_inv, inv_inv, Quotient.smul_mk, smul_eq_mul]
    _ = (π (conjAtSplit w₀ j.val⁻¹) v).coeff t := (Representation.coeff_ofMulAction _ _ _).symm
    _ = χ j⁻¹ * v.coeff t := by
        rw [h_eigen, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- If the Hecke function `f` is not zero on the coset of `t`, the inverse transpose of the
component of `t` at `w₀` is an integral matrix. -/
lemma dualComponent_mem_matrix {t : GL n (𝔸f E)} (ht : heckeCosetFn f t ≠ 0) :
    (dualComponent w₀ t).val ∈ (LocInt w₀.1 : Set (LocField w₀.1)).matrix :=
  fun i j ↦ mem_Ô.1 ((heckeAlgebra.mem_GUPlus_of_ne_zero ht).2 j i) w₀.1

/-- Moving a frame `x` that satisfies the sign condition by an element `a` at `w₀` keeps the sign
condition and the weight, so the term of `(x a K, y, μ)` is the value of `f` times the weight. -/
lemma countTerm_mul_conjAtSplit (h_sign : IsSignedFrame x (eigenReflection ε y μ))
    (a : GL n (LocField w₀.1)) :
    countTerm ε f u ⟦markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ a) y μ⟧ =
      heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ a)) * u y.val.charpoly μ := by
  have h_sign' : IsSignedFrame (x * conjAtSplit w₀ a) (eigenReflection ε y μ) := by
    simpa [isSignedFrame_mul_iff 1 (conjAtSplit_mem_GU a), ratConj_eigenReflection] using h_sign
  exact countTerm_mk.trans (ite_eq_left h_sign')

/-- Let `x⁻¹ y⁻¹ x` be a unitary similitude. Moving the frame `x` by an element `a` at `w₀`
conjugates its factor `localAut w₀ y x` at `w₀` by `a` and leaves the rest alone. -/
lemma invAutInFrame_mul_conjAtSplit (h_mem : invAutInFrame y x ∈ GU E n)
    (a : GL n (LocField w₀.1)) :
    invAutInFrame y (x * conjAtSplit w₀ a) = conjAtSplit w₀ (a⁻¹ * localAut w₀ y x * a) *
      ((conjAtSplit w₀ (localAut w₀ y x))⁻¹ * invAutInFrame y x) := by
  have h_comm : invAutInFrame y x * conjAtSplit w₀ a =
      conjAtSplit w₀ (localAut w₀ y x * a * (localAut w₀ y x)⁻¹) * invAutInFrame y x :=
    eq_mul_of_mul_inv_eq (conj_conjAtSplit h_mem a)
  rw [invAutInFrame_mul, mul_assoc, h_comm]
  simp only [map_mul, map_inv, mul_assoc]

variable (𝔑 w₀ x y μ) in
/-- The point of the block of `(xK, y, μ)` with parameter `Y`, for the principal level
`K = levelGU n 𝔑`. -/
abbrev blockPoint (Y : Multiplicative (Matrix n n (LocField w₀.1))) :
    MarkedTriple (levelGU n 𝔑) n :=
  markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

lemma tripleBlock_eq_range_blockPoint :
    tripleBlock (levelGU n 𝔑) w₀ x y μ = range (blockPoint 𝔑 w₀ x y μ) := rfl

/-- Two parameters `Y`, `Y'` give the same point of the block if and only if the element of the
radical with parameter `Y⁻¹ * Y'`, placed at `w₀`, lies in the level `levelGU n 𝔑`. -/
lemma blockPoint_eq_iff (Y Y' : Multiplicative (Matrix n n (LocField w₀.1))) :
    blockPoint 𝔑 w₀ x y μ Y = blockPoint 𝔑 w₀ x y μ Y' ↔ Y⁻¹ * Y' ∈
      ((levelGU n 𝔑).comap (conjAtSplit w₀)).comap (splittingRadical (localAut w₀ y x)) := by
  simp only [markedTriple_eq_iff, and_true, Subgroup.mem_comap, map_mul, map_inv,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- If `𝔑 ≠ 0` and the frame `x` satisfies the sign condition `h_sign`, then `countTerm ε f u`
(the value of `f` times the weight `u`, at classes with the sign condition) is non-zero at only
finitely many points `(x a K, y, μ)` of the block of `(xK, y, μ)`. Here `K = levelGU n 𝔑` and `a`
runs over the radical `1 + e M_n (1 - e)` of `localAut w₀ y x`, placed at `w₀` by `conjAtSplit w₀`;
`localAut w₀ y x` is the inverse transpose of the component of `x⁻¹ y⁻¹ x` at `w₀`, and `e` is its
chosen idempotent. -/
lemma finite_tripleBlock_inter_support (h𝔑 : 𝔑 ≠ 0)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    (tripleBlock (levelGU n 𝔑) w₀ x y μ ∩
      {p : MarkedTriple (levelGU n 𝔑) n | countTerm ε f u ⟦p⟧ ≠ 0}).Finite := by
  -- Let `g = localAut w₀ y x` have idempotent `p(g)`. If the term at `a` is not zero then
  -- `a⁻¹ g a` is integral, and `p(a⁻¹ g a)` is a parameter of `a`; these lie in a compact set.
  set g : GL n (LocField w₀.1) := localAut w₀ y x
  set p : (LocField w₀.1)[X] := splittingPoly g.1.charpoly
  have h_compact : IsCompact ((fun M : Matrix n n (LocField w₀.1) ↦ ofAdd (aeval M p)) ''
      (LocInt w₀.1 : Set (LocField w₀.1)).matrix) :=
    (isCompact_LocInt w₀.1).matrix.image (continuous_ofAdd.comp p.continuous_aeval)
  rw [tripleBlock_eq_range_blockPoint]
  refine finite_range_inter_support (F := fun q ↦ countTerm ε f u ⟦q⟧) ?_ blockPoint_eq_iff
    h_compact fun Y hY ↦ ?_
  · exact (isOpen_comap_conjAtSplit h𝔑).preimage (continuous_radicalHom _)
  set a : GL n (LocField w₀.1) := splittingRadical g Y
  have h_int : (a⁻¹ * g * a).1 ∈ (LocInt w₀.1 : Set (LocField w₀.1)).matrix := by
    rw [countTerm_mul_conjAtSplit h_sign] at hY
    rw [← localAut_mul_conjAtSplit]
    exact dualComponent_mem_matrix (left_ne_zero_of_mul hY)
  -- This parameter gives the same element `a` of the radical, so the same point of the block.
  exact ⟨ofAdd (aeval (a⁻¹ * g * a).1 p), mem_image_of_mem _ h_int,
    by rw [blockPoint, splittingRadical_aeval_conj ⟨Y, rfl⟩]⟩

/-- Let `f` have type `(J, χ)` at the split place `w₀` (it turns vectors fixed by the level into
`χ`-eigenvectors of `J`), let the frame `x` satisfy the sign condition and let `x⁻¹ y⁻¹ x` be a
unitary similitude. The block of `(xK, y, μ)` consists of the `(x a K, y, μ)` with `a` in the
radical of `localAut w₀ y x`, placed at `w₀`. If `χ` is not trivial at some `j ∈ J` in this radical,
the sum over the block of `countTerm ε f u` (the value of `f` times the weight `u`) is zero. -/
lemma finsum_tripleBlock_eq_zero {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) (h_mem : invAutInFrame y x ∈ GU E n)
    {j : J} (hj : j.val ∈ (splittingRadical (localAut w₀ y x)).range) (hχ : χ j ≠ 1) :
    ∑ᶠ p ∈ tripleBlock (levelGU n 𝔑) w₀ x y μ, countTerm ε f u ⟦p⟧ = 0 := by
  -- Write `j g = d⁻¹ g d` with `d` in the radical. Translation by `d` permutes the block and
  -- multiplies each term by `χ j⁻¹ ≠ 1`.
  set g : GL n (LocField w₀.1) := localAut w₀ y x
  obtain ⟨D, hD⟩ := exists_splittingRadical_conj hj
  rw [tripleBlock_eq_range_blockPoint]
  refine finsum_mem_range_eq_zero_of_translate (F := fun p ↦ countTerm ε f u ⟦p⟧) (a := D)
    (c := χ j⁻¹) blockPoint_eq_iff (by simpa using hχ) fun Y ↦ ?_
  set d : GL n (LocField w₀.1) := splittingRadical g D
  set a : GL n (LocField w₀.1) := splittingRadical g Y
  have h_comm : Commute a⁻¹ j.1 := by
    obtain ⟨Z, hZ⟩ := hj
    simpa only [hZ] using ((Commute.all Y Z).map (splittingRadical g)).inv_left
  have h_conj : (d * a)⁻¹ * g * (d * a) = j * (a⁻¹ * g * a) :=
    calc _ = a⁻¹ * (d⁻¹ * g * d) * a := by group
      _ = j * (a⁻¹ * g * a) := by simp only [hD, mul_assoc, h_comm.left_comm]
  have h_value : heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ (d * a))) =
      χ j⁻¹ * heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ a)) := by
    rw [invAutInFrame_mul_conjAtSplit h_mem, invAutInFrame_mul_conjAtSplit h_mem, h_conj, map_mul,
      mul_assoc (conjAtSplit w₀ j.1), heckeCosetFn_conjAtSplit_mul hJ]
  rw [countTerm_mul_conjAtSplit h_sign, countTerm_mul_conjAtSplit h_sign,
    map_mul (splittingRadical g), h_value, mul_assoc]

end Reducible

/-! ### The classes with irreducible polynomial -/

section Irreducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

open _root_.Classical in
/-- The signs of `eigenReflection ε y μ` at the roots of `y`, place by place: `-1` at the place
`v₀` and the roots other than `μ` if `ε` holds, and `1` in all other cases. -/
def reflectionSigns (ε : Prop) (μ : n) (v : InfinitePlace E) (i : n) : ℤˣ :=
  if v = v₀ ∧ ε ∧ i ≠ μ then -1 else 1

omit [Fintype n] in
/-- In the definite case all signs are `1`. -/
lemma reflectionSigns_false (μ : n) : reflectionSigns (E := E) False μ = 1 :=
  funext₂ fun v i ↦ by simp [reflectionSigns]

/-- In odd rank the marked signs have product one: `-1` occurs `card n - 1` times. -/
lemma prod_reflectionSigns (hn : Odd (Fintype.card n)) (μ : n) :
    ∏ v : InfinitePlace E, ∏ i : n, reflectionSigns True μ v i = 1 := by
  refine Finset.prod_eq_one fun v _ ↦ ?_
  by_cases hv : v = v₀
  · simpa [reflectionSigns, hv, Finset.prod_ite, Finset.filter_ne'] using
      (hn.tsub_odd odd_one).neg_one_pow (α := ℤˣ)
  · simp [reflectionSigns, hv]

/-- The matrix that enters the sign condition at the infinite place `v` is `p(y)` under the
embedding `Φ v`, where `p` takes the values `reflectionSigns ε μ v` at the numbered roots of the
characteristic polynomial of `y`. -/
lemma ite_eigenReflection_eq (ε : Prop) (y : GL n E) (μ : n) (v : InfinitePlace E) :
    (if v = v₀ then eigenReflection ε y μ else 1) =
      aeval (y.val.map (Φ v)) (Lagrange.interpolate Finset.univ (numberedRoots (Φ v) y.val.charpoly)
        fun i : n ↦ (reflectionSigns ε μ v i : ℂ)) := by
  by_cases h : v = v₀ ∧ ε
  · obtain ⟨rfl, hε⟩ := h
    have h_signs : (fun i : n ↦ (reflectionSigns ε μ (v₀ : InfinitePlace E) i : ℂ)) =
        fun i : n ↦ if i = μ then 1 else -1 := by
      ext i
      by_cases hi : i = μ <;> simp [reflectionSigns, hε, hi]
    rw [ite_eq_left rfl, eigenReflection, ite_eq_left hε, h_signs]
  · -- All signs are `1`, and both sides are the identity matrix.
    have h_signs : (fun i : n ↦ (reflectionSigns ε μ v i : ℂ)) = 1 := by
      ext i; simp [reflectionSigns, ← and_assoc, h]
    rw [h_signs, Lagrange.interpolate_one (numberedRoots (Φ v) y.1.charpoly).injective.injOn
      ⟨μ, Finset.mem_univ μ⟩, map_one]
    refine ite_eq_right_iff.2 fun hv ↦ ?_
    rw [eigenReflection, ite_eq_right fun hε ↦ h ⟨hv, hε⟩, map_one]

/-- Let `y` have irreducible characteristic polynomial, and let `x⁻¹ y⁻¹ x` be a frame for the
scalar form `ν • 1`. Then `x` is a signed frame for `eigenReflection ε y μ` (a frame for some
hermitian form with the positivity that this matrix prescribes at `v₀`) if and only if `y` is an
elliptic similitude of multiplier `ν`, with the signs `reflectionSigns ε μ` at its roots, of a form
whose Gram matrix in the frame `x` is `c • 1` for a unit `c` of the integral adeles `Ô ℚ`. -/
lemma isSignedFrame_iff_hasSignType {x : GL n (𝔸f E)} {y : GL n E} {ν : ℚ}
    (h_irr : Irreducible y.val.charpoly) (hν : IsScalarFrame (invAutInFrame y x) ν) (ε : Prop)
    (μ : n) :
    IsSignedFrame x (eigenReflection ε y μ) ↔ HasSignType (reflectionSigns ε μ) ν y
      {m : Matrix n n (𝔸f E) | ∃ c : (Ô ℚ)ˣ, m = finAdeleIncl ℚ E c • 1} x := by
  have : Nonempty n := ⟨μ⟩
  have h_inv : (x⁻¹ * toFinGL y * x)⁻¹ = invAutInFrame y x := by simp [invAutInFrame, mul_assoc]
  have h_fix : ratConj y (eigenReflection ε y μ) = eigenReflection ε y μ := by
    rw [ratConj_eigenReflection, mul_inv_cancel_right]
  -- For a form `β`, both sides have the same frame condition and the same positivity conditions.
  constructor
  · rintro ⟨β, h_frame, h_pos⟩
    obtain ⟨h_form, h_root⟩ :=
      IsSignedFrameFor.similitude_and_root_norm ⟨h_frame, h_pos⟩ (by rwa [h_inv]) h_fix
    exact ⟨β, ⟨h_irr, hν.1.ne', h_form, h_root⟩, h_frame,
      by simpa only [ite_eigenReflection_eq] using h_pos⟩
  · rintro ⟨β, -, h_frame, h_pos⟩
    exact ⟨β, h_frame, by simpa only [ite_eigenReflection_eq] using h_pos⟩

/-- The term of the marked count: `countTerm` with the sign condition on the class of
`(xK, y, μ)` taken for the reflection attached to the marked root `μ` of `y`. -/
abbrev markedTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm True f w

/-- The term of the definite count: `countTerm` with the sign condition on the class of
`(xK, y, μ)` taken with all signs `+1`. -/
abbrev definiteTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm False f w

/-- Let the rank be odd and let `f` be a Hecke function of level `𝔑`. If the weight `u` vanishes on
the polynomials that are not irreducible, so that only classes with irreducible characteristic
polynomial contribute, the sum over all classes of `markedTerm f u` (`f` times `u`, with the signs
of the marked root) is that of `definiteTerm f u` (the same with all signs `+1`): a change of signs
of the frame matches the classes. -/
lemma finsum_markedTerm_eq_of_irreducible (hn : Odd (Fintype.card n)) (f : heckeAlgebra n ℂ 𝔑)
    {u : E[X] → n → ℂ} (hu : ∀ P : E[X], ¬Irreducible P → u P = 0) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f u c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f u c := by
  classical
  -- The marked signs have product one, so they give a permutation `σ` of the classes, induced on
  -- the triples `(xK, y, μ)` by a move `x ↦ U * x` of the frame, with `U` depending on `y`, `μ`.
  obtain ⟨σ, hσ⟩ :=
    exists_hasSignType_mul_iff (reflectionSigns True) (prod_reflectionSigns hn) (levelGU n 𝔑)
  refine finsum_eq_of_bijective σ σ.bijective ?_
  rintro ⟨⟨x⟩, y, μ⟩
  -- `U` changes the signs, commutes with the centraliser of `y`, and induces `σ` on this orbit.
  obtain ⟨U, hU_type, hU_comm, hU_move⟩ : ∃ U : GL n (𝔸f E),
      (∀ (ν : ℚ) (η : InfinitePlace E → n → ℤˣ) (S : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (η * reflectionSigns True μ) ν y S x ↔ HasSignType η ν y S (U * x)) ∧
      (∀ z : GL n E, Commute y z → Commute (toFinGL z) U) ∧
      ∀ q : GL n (𝔸f E) ⧸ levelGU n 𝔑, σ ⟦(q, y, μ)⟧ = ⟦(U • q, y, μ)⟧ := hσ y μ
  have h_move : σ ⟦markedTriple (levelGU n 𝔑) x y μ⟧ =
      ⟦markedTriple (levelGU n 𝔑) (U * x) y μ⟧ := hU_move x
  -- The move keeps the argument of `f`; it remains to match the two sign conditions.
  have h_aut : invAutInFrame y (U * x) = invAutInFrame y x := by
    have h_comm : Commute (toFinGL y)⁻¹ U := by
      simpa using hU_comm y⁻¹ (Commute.refl y).inv_right
    simp [invAutInFrame, mul_assoc, h_comm.left_comm]
  change countTerm True f u ⟦markedTriple (levelGU n 𝔑) x y μ⟧ =
    countTerm False f u (σ ⟦markedTriple (levelGU n 𝔑) x y μ⟧)
  rw [h_move, markedTriple, markedTriple, countTerm_mk, countTerm_mk, h_aut]
  by_cases h_zero : heckeCosetFn f (invAutInFrame y x) * u y.val.charpoly μ = 0
  · rw [h_zero, ite_self, ite_self]
  have h_irr : Irreducible y.val.charpoly :=
    by_contra fun h ↦ right_ne_zero_of_mul h_zero (congrFun (hu _ h) μ)
  obtain ⟨ν, hν : IsScalarFrame (invAutInFrame y x) ν⟩ :=
    (heckeAlgebra.mem_GUPlus_of_ne_zero (left_ne_zero_of_mul h_zero)).1
  refine if_congr ?_ rfl rfl
  rw [isSignedFrame_iff_hasSignType h_irr hν,
    isSignedFrame_iff_hasSignType (ν := ν) h_irr (by rwa [h_aut]),
    ← hU_type, reflectionSigns_false, one_mul]

end Irreducible

/-! ### The comparison -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test vectors, and the regular Hecke element that does not kill them

A test vector has a cuspidal type at one split place and is spherical at another.

* `New.Variety.exists_local_hecke_element`: a Hecke element that averages against a character at one
  place.
* `New.Variety.exists_test_function`: the test function `b₁ b₀`, with `b₀` averaging against the
  type at `w₀` and `b₁` acting as a central translate of an injective operator `U_t` at `w₁`.

Conventions: `New.Variety.levelGU` is the principal level `K(𝔑)`, `New.Variety.conjAtSplit` embeds
`GL(E_w)` at a split place `w` into the adelic group, `New.Variety.GU` is the group of similitudes
of the standard form, `New.proIwahori` is the pro-p Iwahori subgroup, and `New.Variety.heckeAlgebra`
is the Hecke algebra inside the group ring, acting through `asAlgebraHom`.

Notions from other files:
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.IsRegularHecke`: f is regular if f(x⁻¹y⁻¹x) ≠ 0, with y in GL_n(E) and x adelic,
  forces the characteristic polynomial of y to be separable.
* `New.Variety.dualComponent`: The inverse transpose of the component at a split place; a left
  inverse of `New.Variety.conjAtSplit`.
* `New.iwahoriHeckeHom`: t ↦ U_t, the mean over `New.proIwahori` composed with the action of a
  dominant diagonal t, on the vectors fixed by `New.proIwahori`.
* `New.Variety.GUPlus`: The monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` for sources.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Valued

namespace New.Variety

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {𝔑 : 𝓞 E}
  {W : Type} [AddCommGroup W] [Module ℂ W]

/-- `v` is a test vector for `π` at the split places `w₀` and `w₁`: it is nonzero, has the
cuspidal type `(J, χ)` at `w₀` and is spherical at `w₁`. The local groups act through
`conjAtSplit`, and the level at `w` is the preimage of `levelGU (Fin a) 𝔑` under
`conjAtSplit w`. -/
structure IsTestVector (𝔑 : 𝓞 E) (π : Representation ℂ (GL (Fin a) (𝔸f E)) W) (v : W)
    (w₀ w₁ : SplitFinPlace E) {J : Subgroup (GL (Fin a) (LocField w₀.val))} (χ : J →* ℂ) :
    Prop where
  /-- The two places are distinct. -/
  place_ne : w₀.val ≠ w₁.val
  /-- `𝔑` does not lie in the conjugate of `w₀`. -/
  notMem_star_fst : 𝔑 ∉ (star w₀.val).asIdeal
  /-- `𝔑` lies in `w₁`. -/
  mem_snd : 𝔑 ∈ w₁.val.asIdeal
  /-- `𝔑` does not lie in the conjugate of `w₁`. -/
  notMem_star_snd : 𝔑 ∉ (star w₁.val).asIdeal
  /-- The level at `w₀` lies in `J`. -/
  level_le : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₀) ≤ J
  /-- `J` lies in the maximal compact subgroup at `w₀`. -/
  le_localIntGL : J ≤ localIntGL (Fin a) w₀.val
  /-- `χ` is non-trivial on the part of `J` in every unipotent radical. -/
  isCuspidalType : IsCuspidalType J χ
  /-- The level at `w₁` lies in the pro-`p` Iwahori subgroup. -/
  level_le_proIwahori : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₁) ≤ proIwahori
  /-- The vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- `J` acts on `v` by `χ`. -/
  isEigenvector : v ∈ levelSpace (π.comp (conjAtSplit w₀)) J χ
  /-- The maximal compact subgroup at `w₁` fixes `v`. -/
  fixed : v ∈ levelSpace (π.comp (conjAtSplit w₁)) (localIntGL (Fin a) w₁.val)

/-- Averaging at one split place `w` of the CM field `E` whose conjugate does not contain `𝔑`, for a
representation `π` of `GL_a(𝔸f E)` on `W`, with the local group `GL_a(E_w)` acting through
`conjAtSplit w`. Let `J ≤ GL_a(O_w)` contain the local level, let `χ` be a character of `J` trivial
on it, let `t ∈ GL_a(E_w)`, and let `z` be central with `z · conjAtSplit w t` in `GUPlus`. Then some
Hecke element `b` is supported on the elements `conjAtSplit w j * z * conjAtSplit w t` for `j ∈ J`,
sends vectors of level `𝔑` to vectors on which `J` acts by `χ`, and satisfies `(T * π z⁻¹)(b x) = y`
for every endomorphism `T` of `W` and all `x`, `y` with `T(π(conjAtSplit w (j t)) x) = χ j • y` for
all `j ∈ J`. -/
lemma exists_local_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} {J : Subgroup (GL (Fin a) (LocField w.val))} {z : GL (Fin a) (𝔸f E)}
    (hJ : J ≤ localIntGL (Fin a) w.val) (χ : J →* ℂ)
    (hχ : ∀ g : GL (Fin a) (LocField w.val), conjAtSplit w g ∈ levelGU (Fin a) 𝔑 →
      ∃ hg : g ∈ J, χ ⟨g, hg⟩ = 1)
    (hw : 𝔑 ∉ (star w.val).asIdeal) (t : GL (Fin a) (LocField w.val))
    (hz : ∀ g : GL (Fin a) (𝔸f E), Commute g z) (hzt : z * conjAtSplit w t ∈ GUPlus E (Fin a)) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ spanOn ℂ (range fun j : J ↦ conjAtSplit w j * (z * conjAtSplit w t)) ∧
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) J χ ∧
      ∀ {x : W} (T : Module.End ℂ W) (y : W),
        (∀ j : J, T (π (conjAtSplit w (j.val * t)) x) = χ j • y) →
          (T * π z⁻¹) (π.asAlgebraHom b x) = y := by
  -- Let `U ≤ J` be the open subgroup of the `j` with `j` and `t⁻¹ j t` both of level `𝔑`. The
  -- element `b` is the average of `(χ j)⁻¹ • [r j]` over representatives `j` of `J ⧸ U`.
  let r (j : J) : GL (Fin a) (𝔸f E) := conjAtSplit w j * (z * conjAtSplit w t)
  have hχ_ne (j : J) : χ j ≠ 0 := (χ.toHomUnits j).ne_zero
  have h𝔑_ne : 𝔑 ≠ 0 := (ne_of_mem_of_not_mem (zero_mem _) hw).symm
  let L : OpenSubgroup (GL (Fin a) (LocField w.val)) :=
    ⟨(levelGU (Fin a) 𝔑).comap (conjAtSplit w), isOpen_comap_conjAtSplit h𝔑_ne⟩
  let L' : OpenSubgroup (GL (Fin a) (LocField w.val)) :=
    L ⊓ L.comap (MulAut.conj t⁻¹) (IsTopologicalGroup.continuous_conj _)
  let U : Subgroup J := L'.subgroupOf J
  -- An open subgroup has finite index in the compact group `localIntGL`, hence in `J`.
  have h_fin : Fintype (J ⧸ U) := U.fintypeOfIndexNeZero fun h_index ↦
    (isCompact_localIntGL _).relIndex_ne_zero L'.isOpen' (relIndex_eq_zero_of_le_right hJ h_index)
  let f (j : J) : ℂ := (χ j * Fintype.card (J ⧸ U))⁻¹
  let b : MonoidAlgebra ℂ (GL (Fin a) (𝔸f E)) := ∑ q : J ⧸ U, f q.out • .single (r q.out) 1
  have h_supp : b ∈ spanOn ℂ (range r) :=
    sum_smul_mem _ _ fun q _ ↦ subset_span ⟨r q.out, mem_range_self q.out, rfl⟩
  -- On a vector `x` of level `𝔑` of any representation `ρ`, `b` acts as the operator `heckeFun`
  -- of `f` on `J` applied to `ρ (r 1) x`, which `U` fixes because `z` is central and `t⁻¹ U t`
  -- has level `𝔑`.
  have h_eigen : b ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) J χ := by
    intro V _ _ ρ x hx
    have h_fix : ρ (r 1) x ∈ levelSpace (ρ.comp ((conjAtSplit w).domRestrict J)) U := by
      refine mem_levelSpace.mpr fun k ↦ ?_
      -- `t⁻¹ k t` has level `𝔑`, so it fixes `x`
      have h_fix_k :
          ρ (conjAtSplit w (MulAut.conj t⁻¹ ((k : J) : GL (Fin a) (LocField w.val)))) x = x := by
        simpa using mem_levelSpace.mp hx ⟨_, k.property.right⟩
      simpa [r, ← Module.End.mul_apply, ← map_mul, mul_assoc, (hz _).left_comm] using
        congrArg (ρ (r 1)) h_fix_k
    have h_right (j : J) (k : U) : f (j * k) = f j := by
      obtain ⟨hk_J, hχ_k⟩ := hχ _ k.property.left
      simp [f, show χ k = 1 from hχ_k]
    have h_left (j : J) (k : (⊤ : Subgroup J)) : χ.domRestrict ⊤ k * f (k * j) = f j := by
      have hk_ne : χ k ≠ 0 := hχ_ne k
      simp [f, field]
    simpa [b, r, heckeFun, finsum_eq_sum_of_fintype] using
      heckeFun_mem_levelSpace (toFinite _) h_right h_left h_fix
  -- `b` is in the Hecke algebra by `mem_heckeAlgebra_of_mem_fixedToEigen`. Each `r j` lies in
  -- `GUPlus` (from `hJ` and `hzt`) and commutes with every `d` that commutes with the image of
  -- `conjAtSplit w` (from `hz`). Invariance under the level at `w` is `h_eigen`, since `χ` is
  -- trivial on that level.
  have h_terms : ∀ g ∈ range r, g ∈ GUPlus E (Fin a) ∧
      ∀ d : GL (Fin a) (𝔸f E), (∀ m : GL (Fin a) (LocField w.val), Commute d (conjAtSplit w m)) →
        Commute d g := by
    rintro _ ⟨j, rfl⟩
    refine ⟨mul_mem ⟨by simp, ?_⟩ hzt, fun d hd ↦ by simp [r, hd _, hz]⟩
    exact (conjAtSplit_mem_intGL_iff.mpr (hJ j.property)).isIntMatrix_inv
  have h_hecke : b ∈ heckeAlgebra (Fin a) ℂ 𝔑 := by
    refine mem_heckeAlgebra_of_mem_fixedToEigen hw h_supp h_terms fun V _ _ ρ x hx l ↦ ?_
    obtain ⟨hl, hχl⟩ := hχ _ l.property
    simpa [hχl] using h_eigen hx ⟨l, hl⟩
  refine ⟨⟨b, h_hecke⟩, h_supp, h_eigen, fun {x} T y hT ↦ ?_⟩
  -- The central `z` cancels, and each term of the average contributes `y / #(J ⧸ U)`.
  have h_card : (Fintype.card (J ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_term (j : J) :
      f j • T (π z⁻¹ (π (r j) x)) = (Fintype.card (J ⧸ U) : ℂ)⁻¹ • y := by
    have h_cancel : z⁻¹ * r j = conjAtSplit w (j.val * t) := by simp [r, (hz _).left_comm]
    have h_act : π z⁻¹ (π (r j) x) = π (conjAtSplit w (j.val * t)) x := by
      rw [← h_cancel, map_mul π z⁻¹ (r j), Module.End.mul_apply]
    have h_coeff : f j * χ j = (Fintype.card (J ⧸ U) : ℂ)⁻¹ := by simp [f, hχ_ne]
    rw [h_act, hT j, smul_smul, h_coeff]
  calc (T * π z⁻¹) (π.asAlgebraHom (⟨b, h_hecke⟩ : heckeAlgebra (Fin a) ℂ 𝔑) x)
      = ∑ q : J ⧸ U, f q.out • T (π z⁻¹ (π (r q.out) x)) := by simp [b]
    _ = ∑ _q : J ⧸ U, (Fintype.card (J ⧸ U) : ℂ)⁻¹ • y :=
        Finset.sum_congr rfl fun q _ ↦ h_term q.out
    _ = y := by simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h_card]

/-- `I t I · I s I ⊆ I (t s) I` for the pro-`p` Iwahori subgroup `I = proIwahori` and dominant
diagonal `t`, `s`. -/
lemma dominant_doubleCoset_mul {w : SplitFinPlace E} {t s : Fin a → (LocField w.val)ˣ}
    (ht : t ∈ dominantTorus) (hs : s ∈ dominantTorus) (k l k' l' : proIwahori) :
    ∃ k'' l'' : proIwahori,
      k.val * diagGL t * l.val * (k'.val * diagGL s * l'.val) =
        k''.val * diagGL (t * s) * l''.val := by
  -- Write `l k' = u · (u⁻¹ l k')`, move `u` left across `t` and the rest right across `s`.
  obtain ⟨u, hu, h_rest⟩ : ∃ u ∈ unitriangular id (LocField w.val) ⊓ proIwahori,
      (diagGL s)⁻¹ * (u⁻¹ * (l * k').val) * diagGL s ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori hs (l * k').property
  refine ⟨k * ⟨_, conj_unitriangular_mem_proIwahori ht hu⟩, ⟨_, h_rest⟩ * l', ?_⟩
  simp [mul_assoc]

/-- The adelic elements `g` such that `dualComponent w g`, the inverse transpose of the component
of `g` at `w`, lies in a double coset `I s I`, where `I = proIwahori` and `s` is diagonal and
strictly dominant. -/
def strictlyDominantAt (w : SplitFinPlace E) : Set (GL (Fin a) (𝔸f E)) :=
  {g : GL (Fin a) (𝔸f E) | ∃ s : Fin a → (LocField w.val)ˣ, StrictMono (fun i ↦ v (s i).val) ∧
    ∃ k l : proIwahori, dualComponent w g = k.val * diagGL s * l.val}

/-- The set `New.Variety.strictlyDominantAt w` is closed under products. -/
lemma mul_mem_strictlyDominantAt {w : SplitFinPlace E} {g g' : GL (Fin a) (𝔸f E)}
    (hg : g ∈ strictlyDominantAt w) (hg' : g' ∈ strictlyDominantAt w) :
    g * g' ∈ strictlyDominantAt w := by
  obtain ⟨s, hs, k, l, hg⟩ := hg
  obtain ⟨s', hs', k', l', hg'⟩ := hg'
  refine ⟨s * s', by simpa [Pi.mul_def] using hs.mul hs', ?_⟩
  simpa only [map_mul, hg, hg'] using dominant_doubleCoset_mul hs.monotone hs'.monotone k l k' l'

/-- Let `f` be a Hecke element of level `𝔑` that is a combination of basis elements [g] with
`dualComponent w g` in some `I s I`, for `I = proIwahori` and `s` diagonal strictly dominant.
Suppose `𝔑 ∉ w̄` and the pullback of `levelGU` under `conjAtSplit w` lies in `I`. Then `f` is
regular: for `y ∈ GL_a(E)` and adelic `x`, if f(x⁻¹y⁻¹x) ≠ 0 then the characteristic polynomial of
`y` is separable. -/
lemma isRegularHecke_of_strictlyDominantAt {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) :
    IsRegularHecke f := by
  intro y x hy
  obtain ⟨g, ⟨s, hs, k, l, hg⟩, h_coset⟩ := spanOn.exists_mem_of_cosetFn_ne_zero hf hy
  -- `x⁻¹ y⁻¹ x` differs from `g` by an element of the level, so at `w` it lies in the same double
  -- coset of `proIwahori` as `s`.
  obtain ⟨h_loc, -⟩ := conjAtSplit_dualComponent hw (QuotientGroup.eq.mp h_coset)
  -- As `s` is strictly dominant, such a point is conjugate to a diagonal `s d` with `d` in
  -- `proIwahori`.
  have h_double : k.val * diagGL s * (l.val * dualComponent w (g⁻¹ * (x⁻¹ * toFinGL y⁻¹ * x))) ∈
      iwahoriDoubleCoset s :=
    mul_mem_mul (mul_mem_mul k.prop rfl) (mul_mem l.prop (h_lev h_loc))
  have h_map_one (c : GL (Fin a) (LocField w.val)) :
      GeneralLinearGroup.map (1 : LocField w.val →+* LocField w.val) c = c := rfl
  obtain ⟨c, -, d, hd, h_conj⟩ := exists_inv_mul_mul_map_eq_diagGL_mul hs 1 (by simp) continuous_id
    (fun g ↦ ⟨g, h_map_one g⟩) h_double
  have h_diag :
      (dualComponent w x * c)⁻¹ * dualComponent w (toFinGL y⁻¹) * (dualComponent w x * c) =
        diagGL (s * d) := by
    simpa [← mul_assoc, ← hg, h_map_one] using h_conj
  -- `dualComponent w (toFinGL y⁻¹)` is by definition the transpose of `y` over `LocField w`.
  have h_charpoly : y.val.charpoly.map (algebraMap E (LocField w.val)) =
      ∏ i : Fin a, (X - C ((s * d) i).val) := by
    rw [← charpoly_map, ← charpoly_transpose,
      show (y.val.map (algebraMap E (LocField w.val)))ᵀ = (dualComponent w (toFinGL y⁻¹)).val
        from rfl,
      ← charpoly_units_conj' (dualComponent w x * c), ← charpoly_diagonal]
    congr 1
    simpa [Matrix.mul_inv_rev] using congrArg Units.val h_diag
  rw [← separable_map (algebraMap E (LocField w.val)), h_charpoly, separable_prod_X_sub_C_iff]
  have h_val_eq : (v ∘ fun i ↦ ((s * d) i).val) = fun i ↦ v (s i).val :=
    funext fun i ↦ by simpa using v_diag_eq_one_of_mem_proIwahori hd i
  exact .of_comp (f := v) (by simpa only [h_val_eq] using hs.injective)

/-- The positive powers of a Hecke element whose terms are strictly dominant at `w` are regular, if
the level at `w` lies in `proIwahori` and `𝔑` does not lie in the conjugate of `w`. -/
lemma isRegularHecke_pow_succ_of_strictlyDominantAt {w : SplitFinPlace E}
    (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) (m : ℕ) :
    IsRegularHecke (f ^ (m + 1)) := by
  refine isRegularHecke_of_strictlyDominantAt hw h_lev ?_
  rw [SubmonoidClass.coe_pow]
  induction m with
  | zero => rwa [zero_add, pow_one]
  | succ m ih => exact spanOn.mul ih hf fun _ hg _ hg' ↦ mul_mem_strictlyDominantAt hg hg'

/-- Let the level at `w` lie in `proIwahori` and let `𝔑` not lie in the conjugate of `w`. Then some
Hecke element `b` sends vectors of level `𝔑` to vectors fixed by `proIwahori`, kills no nonzero
vector fixed by `proIwahori`, and commutes with every `c` whose terms are similitudes trivial at
`w`; the terms of `b * c` are strictly dominant at `w`. -/
lemma exists_iwahori_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) proIwahori 1 ∧
      (∀ x ∈ levelSpace (π.comp (conjAtSplit w)) proIwahori, x ≠ 0 → π.asAlgebraHom b x ≠ 0) ∧
      ∀ c ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w).ker).carrier,
        Commute c b.val ∧ b.val * c ∈ spanOn ℂ (strictlyDominantAt w) := by
  -- On `proIwahori`-fixed vectors `b` is a central translate of an injective operator `U_t`.
  -- `ρ` is the local group at `w` on the smooth vectors of `π`; `t` is strictly dominant (`ht`).
  let ρ : Rep ℂ (GL (Fin a) (LocField w.val)) := Rep.of (smoothVectorRep (π.comp (conjAtSplit w)))
  obtain ⟨t, ht, hU_inj⟩ := exists_iwahoriHeckeHom_injective ρ (v_uniformizer _)
  -- A central `z = N⁻¹` makes the inverse of `z t` integral.
  obtain ⟨N, hN, h_int⟩ := exists_forall_mul_mem_Ô (conjAtSplit w (diagGL t)).inv.uncurry
  let z : GL (Fin a) (𝔸f E) :=
    (GeneralLinearGroup.scalar _ (principalIdele (.mk0 N (mod_cast hN))))⁻¹
  have z_central (g : GL (Fin a) (𝔸f E)) : Commute g z := (commute_scalar_GL _ g).inv_right
  -- `z` is a similitude, since its inverse, the scalar `N`, scales the standard form by `N * N`
  have hz : z ∈ GU E (Fin a) := by
    refine ⟨N * N, by simpa, 1, gram_inv_of_gram_eq ?_⟩
    simp [smul_one_eq_diagonal, ← Matrix.diagonal_natCast, Matrix.diagonal_mul_diagonal]
  have h_int_ij (i j : Fin a) : (N : 𝔸f E) * (conjAtSplit w (diagGL t))⁻¹ i j ∈ Ô E := h_int (i, j)
  have hzt : z * conjAtSplit w (diagGL t) ∈ GUPlus E (Fin a) :=
    ⟨mul_mem hz (by simp), fun i j ↦ by simpa [z, ← nsmul_eq_mul'] using h_int_ij i j⟩
  obtain ⟨b, hb_supp, hb_type, hb⟩ := exists_local_hecke_element π (J := proIwahori)
    (sep_subset _ _) 1 (fun _ hg ↦ ⟨h_lev hg, rfl⟩) hw (diagGL t) z_central hzt
  refine ⟨b, hb_type, fun x hx hx_ne h_zero ↦ ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · have hx_fix (g : GL (Fin a) (LocField w.val)) (hg : g ∈ proIwahori) :
        π (conjAtSplit w g) x = x := by simpa using hx ⟨g, hg⟩
    let x' : levelSpace ρ.ρ proIwahori :=
      ⟨⟨x, .mono (residuePreimage ..).mem_nhds_one hx_fix⟩, fun k ↦ Subtype.ext (hx k)⟩
    -- Extend the `proIwahori`-average to a linear map `T` on `W`; then `T z⁻¹ b x = U_t x ≠ 0`.
    obtain ⟨T, hT⟩ := (Submodule.subtype _ ∘ₗ compactMean ρ.ρ proIwahori).exists_extend
    -- `ρ` acts on the smooth vectors of `π` through `conjAtSplit w`, and `U_t` is the mean
    -- over `proIwahori` of the action of `t`.
    have h_smooth (g : GL (Fin a) (LocField w.val)) (y : ρ) :
        ((ρ.ρ g y : ρ) : W) = π (conjAtSplit w g) y := rfl
    have hU_def : (iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' : ρ) =
        compactMean ρ.ρ proIwahori (ρ.ρ (diagGL t) (x' : ρ)) := rfl
    have h_eq : (T * π z⁻¹) (π.asAlgebraHom b x) =
        ((iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' : ρ) : W) :=
      hb T _ fun j ↦ by
        simpa [x', h_smooth, hU_def] using LinearMap.congr_fun hT (ρ.ρ (j * diagGL t) x')
    have hU : iwahoriHeckeHom ρ ⟨t, ht.monotone⟩ x' = 0 :=
      Subtype.ext (Subtype.ext (by simpa [h_zero] using h_eq.symm))
    have hx'_zero : x' = 0 := (injective_iff_map_eq_zero _).mp hU_inj x' hU
    -- `x` is the vector underlying `x'`
    exact hx_ne (congrArg (fun u : levelSpace ρ.ρ proIwahori ↦ ((u : ρ) : W)) hx'_zero)
  · refine Commute.span_left (forall_mem_image.mpr fun g hg ↦ .span_right ?_ _ hb_supp) _ hc
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have h_comm : Commute g (conjAtSplit w j * (z * conjAtSplit w (diagGL t))) := by
      simp [commute_conjAtSplit hg, z_central]
    exact h_comm.map _
  · refine spanOn.mul hb_supp hc (forall_mem_range.mpr fun j g hg ↦ ?_)
    have hg_one : dualComponent w g = 1 := MonoidHom.mem_ker.mp hg.2
    -- `dualComponent w (j z t g)` is `j · N t`, since `dualComponent` inverts the scalar `z`; `N t`
    -- is strictly dominant like `t`
    refine ⟨fun i ↦ .mk0 N (mod_cast hN) * t i, by simpa [StrictMono, zero_lt_iff, hN], j, 1, ?_⟩
    rw [map_mul, map_mul, map_mul, dualComponent_conjAtSplit, dualComponent_conjAtSplit, hg_one]
    simp [z, dualComponent, invTransposeGL, Equiv.symm, Units.ext_iff, Matrix.map_natCast,
      map_zero]

/-- An element of the Hecke algebra of level `𝔑` sends vectors of level `𝔑` to vectors of level
`𝔑`. -/
lemma asAlgebraHom_mem_levelSpace_of_mem_levelSpace
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} (f : heckeAlgebra (Fin a) ℂ 𝔑) {x : W}
    (hx : x ∈ levelSpace π (levelGU (Fin a) 𝔑)) :
    π.asAlgebraHom f.val x ∈ levelSpace π (levelGU (Fin a) 𝔑) :=
  f.property.2 hx

/-- The test function. Let `π` be a representation of `GL_a(𝔸f E)` on `W`, and let `φ` be a test
vector of level `𝔑` (nonzero, of cuspidal type `(J, χ)` at `w₀` and spherical at `w₁`). Suppose `φ`
is fixed by a Hecke element `c` supported on unitary similitudes whose component at `w₁` is `1`.
Then there is a Hecke element `b` such that no power of `b * c` kills `φ`, and every positive power
is regular (nonzero at `x⁻¹y⁻¹x`, `y ∈ GL_a(E)`, only if `y` has separable characteristic
polynomial). Every positive power also sends vectors of level `𝔑` to vectors on which `J`, through
`conjAtSplit w₀`, acts by `χ`. -/
theorem exists_test_function {w₀ w₁ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ}
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W}
    (hφ_lev : φ ∈ levelSpace π (levelGU (Fin a) 𝔑)) (hφ_test : IsTestVector 𝔑 π φ w₀ w₁ χ)
    {c : heckeAlgebra (Fin a) ℂ 𝔑}
    (hc : c.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier)
    (hcφ : π.asAlgebraHom c φ = φ) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑, ∀ m : ℕ,
      π.asAlgebraHom ((b * c) ^ m).val φ ≠ 0 ∧
      IsRegularHecke ((b * c) ^ (m + 1)) ∧
      ((b * c) ^ (m + 1)).val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ := by
  -- Take `b = b₁ b₀`, where `b₀` averages against `χ` over `J` at `w₀` and `b₁` is the element
  -- of `exists_iwahori_hecke_element` at `w₁`.
  -- `χ` is trivial on the level, because the level fixes `φ ≠ 0`.
  have hχ (g : GL (Fin a) (LocField w₀.val)) (hg : conjAtSplit w₀ g ∈ levelGU (Fin a) 𝔑) :
      ∃ h : g ∈ J, χ ⟨g, h⟩ = 1 := by
    refine ⟨hφ_test.level_le hg, smul_left_injective ℂ hφ_test.ne_zero ?_⟩
    -- both `χ ⟨g, _⟩ • φ` and `1 • φ` are the image of `φ` under `conjAtSplit w₀ g`
    exact (mem_levelSpace.mp hφ_test.isEigenvector ⟨g, _⟩).symm.trans
      (mem_levelSpace.mp hφ_lev ⟨_, hg⟩)
  obtain ⟨b₀, hb₀_supp, hb₀_type, hb₀⟩ := exists_local_hecke_element π hφ_test.le_localIntGL χ hχ
    hφ_test.notMem_star_fst 1 Commute.one_right (by simp)
  obtain ⟨b₁, hb₁_type, hb₁_ne, hb₁⟩ :=
    exists_iwahori_hecke_element π hφ_test.notMem_star_snd hφ_test.level_le_proIwahori
  -- `w₁` is neither `w₀` nor its conjugate, so the terms of `b₀ c` are trivial at `w₁`.
  have hw_star : star w₁.val ≠ w₀.val := fun h_eq ↦
    hφ_test.notMem_star_fst (by simpa [← h_eq] using hφ_test.mem_snd)
  have h_term_mem (j : J) :
      conjAtSplit w₀ j * (1 * conjAtSplit w₀ 1) ∈ GU E (Fin a) ⊓ (dualComponent w₁).ker := by
    simp [dualComponent, evalAt_conjAtSplit_of_ne _ hφ_test.place_ne.symm hw_star]
  have hb₀c : b₀.val * c.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier :=
    spanOn.mul hb₀_supp hc (forall_mem_range.mpr fun j g hg ↦ Subgroup.mul_mem _ (h_term_mem j) hg)
  obtain ⟨h_comm_val, h_supp⟩ := hb₁ _ hb₀c
  have h_comm : Commute (b₀ * c) b₁ := Subtype.ext h_comm_val
  have hb₀φ : π.asAlgebraHom b₀ φ = φ := by
    simpa using hb₀ 1 φ (by simpa using hφ_test.isEigenvector)
  -- By induction every power of `b₁ b₀ c` sends `φ` to a nonzero `proIwahori`-fixed vector.
  have h_vec (m : ℕ) :
      π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ ∈
          levelSpace (π.comp (conjAtSplit w₁)) proIwahori ∧
        π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ ≠ 0 := by
    induction m with
    | zero => simpa [hφ_test.ne_zero] using fun g hg ↦ hφ_test.fixed ⟨g, hg.1⟩
    | succ m ih =>
      -- `b₀ c` commutes past the power and fixes `φ`.
      have h_succ : π.asAlgebraHom ((b₁ * (b₀ * c)) ^ (m + 1)).val φ =
          π.asAlgebraHom b₁ (π.asAlgebraHom ((b₁ * (b₀ * c)) ^ m).val φ) := by
        simp [pow_succ', ((h_comm.mul_right rfl).pow_right m).right_comm, hcφ, hb₀φ]
      rw [h_succ]
      exact ⟨hb₁_type (asAlgebraHom_mem_levelSpace_of_mem_levelSpace _ hφ_lev), hb₁_ne _ ih.1 ih.2⟩
  refine ⟨b₁ * b₀, fun m ↦ ?_⟩
  rw [mul_assoc]
  refine ⟨(h_vec m).right, isRegularHecke_pow_succ_of_strictlyDominantAt hφ_test.notMem_star_snd
    hφ_test.level_le_proIwahori h_supp m, ?_⟩
  -- The power begins with `b₀`, which produces `χ`-eigenvectors.
  intro V _ _ ρ x hx
  have h_begin : (b₁ * (b₀ * c)) ^ (m + 1) = b₀ * (c * (b₁ * (b₁ * (b₀ * c)) ^ m)) := by
    rw [pow_succ', ← h_comm, mul_assoc, mul_assoc]
  rw [h_begin, MulMemClass.coe_mul, map_mul]
  exact hb₀_type (asAlgebraHom_mem_levelSpace_of_mem_levelSpace _ hx)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.Lefschetz
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# h-null Hecke elements and the Lefschetz formula as a sum over marked pairs

Translates the geometric vanishing of local terms on a tower of Kuga–Sato varieties into a vanishing
of a sum over marked pairs, which involves only the Hecke function.

* `New.Variety.IsNullHecke`: h-nullity of a Hecke element, a condition on regular elements.
* `New.Variety.OccursInWeight`: a system of eigenvalues θ occurs in weight h.
* `New.Variety.Model.isNullHecke_of_isNullFamily`: h-null on deep levels of the tower implies
  h-null.

Idea: coincidences of two maps to the base are grouped by their marked pair; each fibre has (number
of lattice solutions) · (order of the deck group) points, and the number of solutions cancels the
denominator of the local term.

Notions from other files:
* `New.Variety.GUPlus`: the monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.
* `New.Variety.heckeAlgebra`: the Hecke algebra, the subalgebra of elements ∑ a_g [g] of k[G]
  supported on `GUPlus E n` whose function ∑ a_g 1_{g·levelGU n 𝔑} is left `levelGU n 𝔑`-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.IsNeat`: the level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Variety.ModuliPoint _root_.QuotientAddGroup

variable {E : Type}
  [Field E]
  [CMBase E]
  {d₀ : ℕ}
  {n : Type}
  [Fintype n]
  [DecidableEq n]
  [HasQuadSubfield d₀ E]
  {𝔑 : 𝓞 E}
  {ν : ℕ}
  {R : Subalgebra (𝓞 E) E}

/-- `b` is `h`-null; the condition is void if `b` is not regular. For every `α : Fin ν → 𝓞 E`:
finitely many classes of marked triples (flag `True` of `New.Variety.countTerm`) have a non-zero
term with weight 1 (this part does not depend on `α`), and the sum over the classes of the value of
`b` times the coefficient of `X ^ h` in the local term `New.Variety.localTerm` at `2 α` is 0. Only
even multipliers `2 α` are used: for them the determinant of `1 - 2 α y` on the lattice is odd,
hence non-zero. -/
def IsNullHecke (ν h : ℕ) (b : heckeAlgebra n ℂ 𝔑) : Prop :=
  IsRegularHecke b →
  ∀ α : Fin ν → 𝓞 E,
    (countTerm True b 1).support.Finite ∧
    ∑ᶠ x, countTerm True b (fun P μ ↦ (localTerm (2 * α) P μ).coeff h) x = 0

/-- θ occurs in weight h: for every linear combination p of words in the operators `tauHecke` with
p(θ) = 1, some b·p with b in the Hecke algebra is not `h`-null in the sense of
`New.Variety.IsNullHecke`. -/
def OccursInWeight (a ν : ℕ) (θ : SafePlace 𝔑 → ℕ → ℂ) (h : ℕ) : Prop :=
  ∀ (s : Finset (List (SafePlace 𝔑 × ℕ))) (c : List (SafePlace 𝔑 × ℕ) → ℂ),
    ∑ L ∈ s, c L * (L.map ↿θ).prod = 1 →
    ¬∀ b : heckeAlgebra (Fin a) ℂ 𝔑, IsNullHecke ν h (b * ∑ L ∈ s, c L • (L.map tauHecke).prod)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.WeightOccurs
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient systems from weights and the degrees where Hecke eigensystems occur

A weight `κ` gives a coefficient system on `GL_a(E)`. Its Hecke eigensystems occur in the degrees
given by the jumps of `κ`, in the sense of `New.Variety.OccursInWeight`: the local terms of the
Lefschetz side do not all cancel.

`Φ v` is the embedding that the CM type chooses at `v`, and `v₀` is the base infinite place fixed by
`New.CMBase E`.

* `New.Variety.occursInWeight_of_isTestEigenform`: the Hecke eigenvalues of a test eigenform occur,
  if the character of the coefficients is given by a Schur polynomial and powers of the determinant.
* `New.Variety.exists_isCoefficientSystem`: the coefficient system attached to a weight, and the
  occurrence of the eigensystems of its test vectors.

Notions from other files:
* `New.Weight`: For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.Variety.entryConj`: The endomorphism of the unitary group {g : gᴴg = 1} of matrices over R
  indexed by `n` that applies the involution of R to each entry.
* `New.jumps`: The multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + a − j}, 1 ≤ j ≤ a,
  with λ the highest weight of κ at σ.
* `New.Space.weightRep`: The representation of the rational unitary group on coordinate vectors of
  weight `(κ.1, κ.2)`, through its components at the infinite places and `New.conjWeylRep`.

## Relation to the literature

Known result: Transfer of eigensystems between unitary inner forms differing at a real place. Only
the occurrence is proved here, namely that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), with n odd and a cuspidal type at one split
place. It is proved by comparing two finite counts, without stabilisation. Source: Harris and
Labesse, Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse,
Changement de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The
topological trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math.
132 (1974).
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.IsAlgClosed _root_.LinearMap _root_.Submodule _root_.GRHReadable.New.QuadField _root_.Fin _root_.Matrix.Fin

/-- An endomorphism of a finite-dimensional complex vector space all of whose positive powers have
trace zero is nilpotent. -/
lemma New.Variety.isNilpotent_of_trace_pow_succ_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {f : Module.End ℂ V} (hf : ∀ k : ℕ, (f ^ (k + 1)).trace ℂ V = 0) :
    IsNilpotent f := by
  -- The powers of `f` have the traces of the powers of zero, so the characteristic polynomials
  -- agree.
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℂ V) ℂ V := Module.Free.chooseBasis ℂ V
  have h_trace (k : ℕ) : (toMatrix b b f ^ k).trace =
      (toMatrix b b 0 ^ k).trace + ∑ e ∈ (∅ : Finset ℂ), e ^ k := by
    rw [toMatrix_pow, toMatrix_pow, ← trace_eq_matrix_trace, ← trace_eq_matrix_trace]
    cases k <;> simp [hf]
  rw [isNilpotent_iff_charpoly, ← charpoly_toMatrix f b,
    charpoly_eq_mul_of_trace_pow_add _ ∅ _ h_trace, charpoly_toMatrix, LinearMap.charpoly_zero,
    Finset.prod_empty, mul_one]

/-- For `a` odd, `rootCoeffEval` sends the variable `X 0` to minus the product of the `a` roots. -/
lemma New.Variety.rootCoeffEval_X_zero_of_odd {a : ℕ} [NeZero a] (ha : Odd a) {R : Type}
    [CommRing R] (r : Fin a → R) :
    rootCoeffEval (a := a) (univ.val.map r) (MvPolynomial.X 0) = -univ.prod r := by
  simp [rootCoeffEval, coeff_zero_eq_eval_zero, eval_prod, prod_neg, ha.neg_one_pow, -univ_val_map]

/-- Let `E` be a CM field containing ℚ(i√d₀), and let `w₁` be a finite place of `E` that is split
over the maximal real subfield and divides the level `𝔑`. Any product of the Hecke elements
`τ_{w,j}` (`tauHecke`, in the Hecke algebra of level `K(𝔑)`) at places `w` safe for `𝔑` (among other
things, `𝔑 ∉ w` and `𝔑` lies in no place over the conjugate of the place below `w`) lies in the span
of the group elements `[g]` with `g` a unitary similitude (`gᴴ g` a scalar finite idele of ℚ) whose
component at `w₁` is trivial. Here the component is taken via `dualComponent w₁`, the inverse
transpose of the `w₁`-component in `GL_a(E_{w₁})`. -/
lemma New.Variety.prod_map_tauHecke_mem_spanOn {E : Type} [Field E] [NumberField E] [IsCMField E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {w₁ : SplitFinPlace E} (hw₁ : 𝔑 ∈ w₁.val.asIdeal)
    (L : List (SafePlace 𝔑 × ℕ)) :
    (L.map tauHecke).prod.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by
  induction L with
  | nil => exact subset_span ⟨1, Subgroup.one_mem _, by simp [MonoidAlgebra.one_def]⟩
  | cons s L ih =>
    obtain ⟨⟨v, hv_safe⟩, j⟩ := s
    refine spanOn.mul heckeSum_mem_spanOn ih ?_
    rintro _ ⟨U, rfl⟩ g
    have h_GU : invHeckeIsogeny (v : SplitFinPlace E) U ∈ GU E (Fin a) :=
      And.left (invHeckeIsogeny_mem_GUPlus _ U)
    refine Subgroup.mul_mem _ ⟨h_GU, ?_⟩
    -- Both factors of `invHeckeIsogeny` are trivial at `w₁`, because `w₁` divides `𝔑`, whereas a
    -- safe place and the places over the conjugate of the place below it do not.
    -- (`h_notMem` says that `𝔑 ∉ v`, and `h_notMem_conj` that `𝔑` lies in no place over the
    -- conjugate of the place below `v`.)
    obtain ⟨-, h_notMem, h_notMem_conj⟩ := hv_safe
    have h_below_ne : (w₁ : FinPlace E).below (QuadField d₀) ≠
        star ((v : FinPlace E).below (QuadField d₀)) :=
      fun h_below ↦ h_notMem_conj _ h_below hw₁
    have h_ne : (w₁ : FinPlace E) ≠ (v : FinPlace E) :=
      fun h_eq ↦ h_notMem (by rwa [← h_eq])
    have h_star_ne : star (w₁ : FinPlace E) ≠ (v : FinPlace E) :=
      fun h_eq ↦ h_below_ne (by rw [← h_eq, below_star, star_star])
    suffices h_triv :
        (invHeckeIsogeny (v : SplitFinPlace E) U).map (evalAt (w₁ : FinPlace E)) = 1 by
      simp [dualComponent, h_triv]
    rw [invHeckeIsogeny, map_mul, evalAt_conjAtSplit_of_ne (hu := h_ne) (hu' := h_star_ne),
      mul_one]
    -- `uniformizerNorm v` is a norm of a local idele at `v`, so the central scalar is trivial
    -- at `w₁`.
    rw [uniformizerNorm, ← map_pow, ← map_inv, ← map_pow, ← map_inv]
    exact evalAt_centralScalar_of_ne h_below_ne _

/-- A word `L` in the Hecke operators `tauHecke` at safe places acts on a common eigenvector `φ`
of the operators `heckeSum`, with eigenvalues `θ`, by the product of the eigenvalues of its
letters. -/
lemma New.Variety.asAlgebraHom_prod_map_tauHecke_apply {E : Type} [Field E] [NumberField E]
    [IsCMField E] {a d₀ : ℕ} [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W]
    {𝔑 : 𝓞 E} {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W} {θ : SafePlace 𝔑 → ℕ → ℂ}
    (h_eig : ∀ (w : SafePlace 𝔑) (j : ℕ), π.asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ = θ w j • φ)
    (L : List (SafePlace 𝔑 × ℕ)) :
    π.asAlgebraHom (L.map tauHecke).prod.val φ = (L.map ↿θ).prod • φ := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have h_head : π.asAlgebraHom (tauHecke s).val φ = ↿θ s • φ := h_eig s.1 s.2
    simp [ih, h_head, smul_smul, mul_comm, -SubmonoidClass.coe_list_prod]

/-- The local terms of a regular element `y`, summed over the marked eigenvalue. Let `q` be the
Schur polynomial of `l` at `Φ v₀`, and `(-X 0) ^ m` (for `a` odd, the `m`-th power of the product of
the roots) at the conjugate of `Φ v₀` and at the `Φ v` with `v ≠ v₀`. Let `μ k` be the numbered
roots of `y` at `Φ v₀`. The `k`-th term is the `k`-th Lagrange basis polynomial of the `μ` at
`μ k * X`, times the product over `σ` of `q σ` at `lieRoots`. These are the roots `r` of `σ y`,
taken as `r X` if the eigenline of `r` lies in the Lie algebra and as `r` otherwise: at `Φ v₀` only
the marked root, at its conjugate all but one, at the other `Φ v` all, at their conjugates none.
Then the sum is the product over `σ` of the values of `q σ` at the eigenvalues of `σ y`, times
`∑ k, X ^ l k` shifted by a fixed power of `X`. -/
lemma New.Variety.sum_basis_comp_mul_prod_rootCoeffEval_eq {E : Type} [Field E] [CMBase E] {a : ℕ}
    [NeZero a] (ha : Odd a) {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    ∑ k : Fin a,
        (Lagrange.basis univ (numberedRoots (Φ v₀) y.val.charpoly) k).comp
            (X * C (numberedRoots (Φ v₀) y.val.charpoly k)) *
          ∏ σ : E →+* ℂ, rootCoeffEval
            (lieRoots y.val.charpoly (numberedRoots (Φ v₀) y.val.charpoly k) σ) (q σ) =
      C (∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ)) *
        ∑ k : Fin a, X ^ (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l k) := by
  -- Evaluate the factor at each embedding. Only the one at `Φ v₀` depends on the marked root `r k`,
  -- and there the sum over `k` is `sum_lagrange_smul_rootCoeffEval`; the others are constants
  -- times powers of `X`.
  set P : E[X] := y.val.charpoly
  set r : Fin a ↪ ℂ := numberedRoots (Φ v₀) P
  let s (σ : E →+* ℂ) : ℂ := rootCoeffEval (P.map σ).roots (q σ)
  have h_roots (σ : E →+* ℂ) : (P.map σ).roots = univ.val.map (numberedRoots σ P : Fin a ↪ ℂ) :=
    roots_eq_map_numberedRoots hy σ
  -- At `Φ v₀` only the marked root is multiplied by `X`.
  have h_marked (k : Fin a) : lieRoots P (r k) (Φ v₀) =
      univ.val.map fun k' : Fin a ↦ (if k' = k then X else 1) * C (r k') := by
    simp [lieRoots, IsLieRoot, h_roots, r, -ite_mul, -univ_val_map]
  -- At its conjugate `a - 1` roots are multiplied by `X`.
  have h_conj (k : Fin a) : rootCoeffEval (lieRoots P (r k) (star (Φ v₀))) (q (star (Φ v₀))) =
      X ^ (m * (a - 1)) * C (s (star (Φ v₀))) := by
    simp only [s, lieRoots, hq_conj, roots_map_conjugate]
    -- `ite_mul` is left out so that the factors `if … then X else 1` stay whole for `prod_ite`
    simp [IsLieRoot, h_roots, rootCoeffEval_X_zero_of_odd ha, -ite_mul,
      (RingHom.injective _).eq_iff,
      prod_ite, filter_ne', mul_pow, r, ← pow_mul', prod_mul_distrib, -univ_val_map]
  -- At another place `v` all `a` roots at `Φ v` are multiplied by `X`, and none at its conjugate.
  have h_other (k : Fin a) (v : {v // v ≠ v₀}) :
      rootCoeffEval (lieRoots P (r k) (Φ v.val)) (q (Φ v.val)) = X ^ (m * a) * C (s (Φ v.val)) := by
    simp [s, hq_other v v.prop, lieRoots, IsLieRoot, v.prop, h_roots,
      rootCoeffEval_X_zero_of_odd ha,
      mul_pow, prod_mul_distrib, -univ_val_map]
    -- what is left is `A ^ m * (X ^ a) ^ m = X ^ (m * a) * A ^ m`
    ring
  have h_other_conj (k : Fin a) (v : {v // v ≠ v₀}) :
      rootCoeffEval (lieRoots P (r k) (star (Φ v.val))) (q (star (Φ v.val))) =
        C (s (star (Φ v.val))) := by
    simp [s, lieRoots, IsLieRoot, v.prop, ← rootCoeffEval_map]
  have h_sum_marked : ∑ k : Fin a, (Lagrange.basis univ r k).comp (X * C (r k)) *
      rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) = C (s (Φ v₀)) * ∑ k : Fin a, X ^ l k := by
    simpa only [h_marked, s, h_roots, hq, smul_eq_mul, comp_eq_aeval] using
      sum_lagrange_smul_rootCoeffEval l r
  -- The factors at the embeddings other than `Φ v₀` do not depend on `k`: they give `X ^ N * C c`.
  set N : ℕ := m * (a - 1 + a * (Core.numInfPlaces E - 1)) with hN
  set c : ℂ := s (star (Φ v₀)) * ∏ v : {v // v ≠ v₀}, s (Φ v.val) * s (star (Φ v.val)) with hc
  have h_prod (k : Fin a) : ∏ σ : E →+* ℂ, rootCoeffEval (lieRoots P (r k) σ) (q σ) =
      X ^ N * C c * rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) := by
    simp [hN, hc, prod_embeddings_eq_prod_pairs, prod_eq_mul_prod_subtype_ne _ v₀, h_conj, h_other,
      h_other_conj, prod_mul_distrib]
    ring
  have h_const : ∏ σ : E →+* ℂ, s σ = s (Φ v₀) * c := by
    rw [hc, prod_embeddings_eq_prod_pairs, prod_eq_mul_prod_subtype_ne _ v₀, mul_assoc]
  calc _ = X ^ N * C c * ∑ k : Fin a, (Lagrange.basis univ r k).comp (X * C (r k)) *
        rootCoeffEval (lieRoots P (r k) (Φ v₀)) (q (Φ v₀)) := by
        simp only [h_prod, mul_sum, mul_left_comm]
    _ = C (∏ σ : E →+* ℂ, s σ) * ∑ k : Fin a, X ^ (N + l k) := by
        simp only [h_sum_marked, h_const, pow_add, ← mul_sum, map_mul]
        ring

/-- `φ` is a definite form of level `𝔑` with coefficients in `ξ`, a test vector, and an
eigenvector of the Hecke operators at the safe places with eigenvalues `θ`. -/
structure New.Variety.IsTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W] (𝔑 : 𝓞 E)
    (ξ : Representation ℂ (GL (Fin a) E) W) (φ : GL (Fin a) (𝔸f E) → W)
    (θ : SafePlace 𝔑 → ℕ → ℂ) : Prop where
  /-- `φ` is a form on the definite frames. -/
  mem_definiteForms : φ ∈ definiteForms 𝔑 ξ
  /-- `φ` is a test vector at some split places `w₀`, `w₁`, for some type `(J, χ)` at `w₀`. -/
  exists_isTestVector : ∃ (w₀ w₁ : SplitFinPlace E)
    (J : Subgroup (GL (Fin a) (LocField w₀.val))) (χ : J →* ℂ),
    IsTestVector 𝔑 (rightRegular ℂ (GL (Fin a) (𝔸f E)) W) φ w₀ w₁ χ
  /-- The `j`-th Hecke operator at `w` multiplies `φ` by `θ w j`. -/
  heckeSum_apply (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ =
      θ w j • φ

/-- Inverting nonzero numbers `r i` and reversing their order in a generalized Vandermonde
determinant amounts to replacing the exponents `w j` by `a - 1 - w j.rev`, up to the factor
`(∏ r) ^ (1 - a)`. -/
lemma New.Variety.det_inv_rev_zpow {a : ℕ} {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0)
    (w : Fin a → ℤ) :
    (of fun i j : Fin a ↦ (r i.rev)⁻¹ ^ w j).det =
      univ.prod r ^ (1 - a : ℤ) * (of fun i j : Fin a ↦ r i ^ (a - 1 - w j.rev)).det := by
  rw [← det_zpow_add h_ne, ← det_submatrix_equiv_self revPerm
    (of fun i j : Fin a ↦ r i ^ ((1 - a : ℤ) + (a - 1 - w j.rev)))]
  simp [← add_sub_assoc, submatrix]

/-- The bialternant formula with integer exponents: if `l = m + k`, then the Schur polynomial of `l`
at nonzero numbers `r i`, times the Vandermonde determinant, is `(∏ r) ^ m * det (r i ^ k j)`. -/
lemma New.Variety.rootCoeffEval_genericSchur_mul_det_zpow {a : ℕ} {r : Fin a → ℂ}
    (h_ne : ∀ i : Fin a, r i ≠ 0)
    {l : Fin a → ℕ} {m : ℕ} {k : Fin a → ℤ} (hl : ∀ j : Fin a, (l j : ℤ) = m + k j) :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (of fun i j : Fin a ↦ r i ^ (j : ℤ)).det =
      univ.prod r ^ m * (of fun i j : Fin a ↦ r i ^ k j).det := by
  have h_exponents :
      (of fun i j : Fin a ↦ r i ^ l j) = of fun i j : Fin a ↦ r i ^ ((m : ℤ) + k j) := by
    simp_rw [← zpow_natCast, hl]
  have h_vandermonde : vandermonde r = of fun i j : Fin a ↦ r i ^ (j : ℤ) := by
    simp [vandermonde]
  rw [← h_vandermonde, rootCoeffEval_genericSchur_mul_det, h_exponents, det_zpow_add h_ne,
    zpow_natCast]

open scoped _root_.Classical in
/-- Weyl's character formula for a twist of `weylRep κ.1 κ.2`, for `a` odd. At the places `v` with
`p v` the regular element `y` enters through `Φ v y⁻¹`, at the others through the transpose of
its conjugate. The character, times the `m`-th power of the norm of `det y`, is the product of the
values of `q σ` at the eigenvalues of `σ y`. Above each place one `q σ` gives `det ^ m`; the other
is a Schur polynomial whose exponents come from those, `u v`, of Weyl's formula. -/
lemma New.Variety.mul_trace_weylRep_eq_prod_rootCoeffEval {E : Type} [Field E] [CMType E] {a : ℕ}
    [NeZero a]
    (ha : Odd a) (κ : Weight E) (p : InfinitePlace E → Prop) {u : InfinitePlace E → Fin a → ℤ}
    (hu : ∀ (v : InfinitePlace E) (j : Fin a),
      u v j = κ.2 v + ↑(diagramWeight (rankAt fun _ : InfinitePlace E ↦ Fin a) κ.1 (v, j.rev) + j))
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : (E →+* ℂ) → Fin a → ℕ} {m : ℕ}
    (hl_pos : ∀ v : InfinitePlace E, p v → ∀ j : Fin a, (l (Φ v) j : ℤ) = m + (a - 1 - u v j.rev))
    (hq_pos : ∀ v : InfinitePlace E, p v → q (Φ v) = genericSchur (l (Φ v)))
    (hq_conj_pos : ∀ v : InfinitePlace E, p v → q (star (Φ v)) = (-.X 0) ^ m)
    (hl_neg : ∀ v : InfinitePlace E, ¬p v → ∀ j : Fin a, (l (star (Φ v)) j : ℤ) = m + u v j)
    (hq_neg : ∀ v : InfinitePlace E, ¬p v → q (Φ v) = (-.X 0) ^ m)
    (hq_conj_neg : ∀ v : InfinitePlace E, ¬p v → q (star (Φ v)) = genericSchur (l (star (Φ v))))
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace =
      ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ) := by
  -- Number the eigenvalues `r σ` of `σ y`, and the eigenvalues `x v` of the component at `v`.
  let r (σ : E →+* ℂ) : Fin a ↪ ℂ := numberedRoots σ y.val.charpoly
  have h_roots (σ : E →+* ℂ) : (y.val.charpoly.map σ).roots = univ.val.map (r σ) :=
    roots_eq_map_numberedRoots hy σ
  have h_ne (σ : E →+* ℂ) (i : Fin a) : r σ i ≠ 0 :=
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (isRoot_numberedRoots hy σ i))
  have h_det (σ : E →+* ℂ) : σ y.val.det = univ.prod (r σ) := by
    simp [RingHom.map_det, det_eq_prod_roots_charpoly, charpoly_map, h_roots, List.prod_ofFn]
  have hx_inj (v : InfinitePlace E) :
      Function.Injective fun i : Fin a ↦ if p v then (r (Φ v) i.rev)⁻¹ else r (star (Φ v)) i := by
    intro i j
    by_cases hv : p v <;> simp [hv]
  let x (v : InfinitePlace E) : Fin a ↪ ℂ :=
    ⟨fun i ↦ if p v then (r (Φ v) i.rev)⁻¹ else r (star (Φ v)) i, hx_inj v⟩
  have hx_root (v : InfinitePlace E) (i : Fin a) : IsRoot
      (if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).val.charpoly (x v i) := by
    by_cases hv : p v
    · -- `coe_units_inv` and `IsRoot.def` are erased because with them simp rewrites the goal past
      -- `mem_spectrum_iff_isRoot_charpoly`.
      simpa [x, hv, -coe_units_inv, -IsRoot.def, ← mem_spectrum_iff_isRoot_charpoly] using
        isRoot_numberedRoots hy (Φ v) i.rev
    · simpa [x, hv] using isRoot_numberedRoots hy (star (Φ v)) i
  -- Multiply by the Vandermonde determinants of the `x v`, apply Weyl's formula, and compare the
  -- factors place by place.
  apply mul_right_cancel₀
    (prod_ne_zero_iff.mpr fun v (_hv : v ∈ univ) ↦ det_vandermonde_ne_zero_iff.mpr (x v).injective)
  -- Weyl's formula turns the trace times the Vandermonde determinants into a product over the
  -- places `v` of determinants in the `x v`, with the exponents `u v`.
  simp_rw [mul_assoc, trace_weylRep _ _ hx_root, ← hu]
  -- The other side is a product over the embeddings; they come in pairs `Φ v`, `star (Φ v)`.
  simp_rw [h_det, h_roots, prod_embeddings_eq_prod_pairs, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [show vandermonde (x v) = of fun i j : Fin a ↦ x v i ^ (j : ℤ) by simp [vandermonde]]
  by_cases hv : p v
  · -- Both determinants in the inverted eigenvalues give the same factor `(∏ r) ^ (1 - a)`.
    have h_bialternant : rootCoeffEval (univ.val.map (r (Φ v))) (genericSchur (l (Φ v))) *
        (of fun i j : Fin a ↦ r (Φ v) i ^ (j : ℤ)).det = univ.prod (r (Φ v)) ^ m *
        (of fun i j : Fin a ↦ r (Φ v) i ^ (a - 1 - u v j.rev)).det :=
      rootCoeffEval_genericSchur_mul_det_zpow (h_ne (Φ v)) (hl_pos v hv)
    have h_rev (j : Fin a) : (a - 1 - j.rev : ℤ) = j := by simp [Fin.val_rev]
    simp only [hq_pos v hv, hq_conj_pos v hv, x, hv, ite_true, Function.Embedding.coeFn_mk, h_rev,
      map_pow, map_neg, det_inv_rev_zpow (h_ne (Φ v)), rootCoeffEval_X_zero_of_odd ha, neg_neg,
      prod_mul_distrib]
    -- What is left is `h_bialternant` times the factors that the two sides share.
    linear_combination
      -univ.prod (r (star (Φ v))) ^ m * univ.prod (r (Φ v)) ^ (1 - a : ℤ) * h_bialternant
  · have h_bialternant :
        rootCoeffEval (univ.val.map (r (star (Φ v)))) (genericSchur (l (star (Φ v)))) *
        (of fun i j : Fin a ↦ r (star (Φ v)) i ^ (j : ℤ)).det = univ.prod (r (star (Φ v))) ^ m *
        (of fun i j : Fin a ↦ r (star (Φ v)) i ^ u v j).det :=
      rootCoeffEval_genericSchur_mul_det_zpow (h_ne (star (Φ v))) (hl_neg v hv)
    simp only [hq_neg v hv, hq_conj_neg v hv, x, hv, ite_false, Function.Embedding.coeFn_mk,
      map_pow, map_neg, rootCoeffEval_X_zero_of_odd ha, neg_neg, prod_mul_distrib]
    linear_combination -univ.prod (r (Φ v)) ^ m * h_bialternant

/-- In the representation `weylRep κ.1 κ.2` of weight `κ` (`New.weylRep`), a family whose component
at `v` is the scalar `t ^ ε v` acts by a power of `t`: the exponent is the sum of the `ε v` times
the degree of the weight at `v`. -/
lemma New.Variety.weylRep_of_scalar {E : Type} [Field E] [NumberField E] {a : ℕ} (κ : Weight E)
    {t : ℂ} (ht : t ≠ 0) {ε : InfinitePlace E → ℤ} {g : InfinitePlace E → GL (Fin a) ℂ}
    (hg : ∀ v : InfinitePlace E, (g v).val = t ^ ε v • 1) :
    weylRep κ.1 κ.2 g =
      t ^ (∑ v : InfinitePlace E, ε v * (a * κ.2 v + ∑ h ∈ Finset.range a, h * κ.1 v h)) • 1 := by
  -- On each component the scalar `t ^ ε v` acts through the Schur functor by its degree; the
  -- exponents add up.
  simp [weylRep, hg, schur_smul, Units.smul_def, smul_smul, ← zpow_natCast, ← _root_.zpow_mul,
    ← DiscreteSeries.zpow_sum_of_ne_zero ht, ← zpow_add₀ ht, mul_add, sum_add_distrib, mul_assoc]

open scoped _root_.Classical in
/-- The complex embeddings of `QuadField d₀` are `s₀` and its conjugate. -/
lemma New.Variety.pair_star_eq_univ {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s₀ : QuadField d₀ →+* ℂ) :
    ({star s₀, s₀} : Finset (QuadField d₀ →+* ℂ)) = univ := by
  exact eq_univ_of_card _ (by simp [Embeddings.card, finrank_eq_two])

lemma New.Variety.eq_star_or_eq {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    s = star s₀ ∨ s = s₀ := by
  classical
  simpa [← pair_star_eq_univ s₀] using mem_univ s

/-- Exactly one of `s` and its conjugate is `s₀`. -/
lemma New.Variety.conjugate_eq_iff_ne {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    ComplexEmbedding.conjugate s = s₀ ↔ s ≠ s₀ := by
  change star s = s₀ ↔ s ≠ s₀
  rcases eq_star_or_eq s s₀ with rfl | rfl <;> simp

open scoped _root_.Classical in
/-- An embedding of `E` restricts to `s₀` or to its conjugate. -/
lemma New.Variety.apply_eq_ite_comp_eq {E : Type} [Field E] {d₀ : ℕ} [Fact (d₀ % 4 = 3)]
    (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (σ : E →+* ℂ) (x : QuadField d₀) :
    σ (i x) = if σ.comp i = s₀ then s₀ x else star s₀ x := by
  have h_ne : star s₀ ≠ s₀ := by simp
  rw [← RingHom.comp_apply σ i x]
  rcases eq_star_or_eq (σ.comp i) s₀ with h_star | h_self
  · simp [h_star, h_ne]
  · simp [h_self]

open scoped _root_.Classical in
/-- An extension to `GL (Fin a) E` of the embedding of the unitary group at the infinite places:
`z` goes to `Φ v z` if `p v` holds, and to the inverse transpose of its conjugate if not. -/
noncomputable def New.Variety.extendedEmbedding {E : Type} [Field E] [CMType E] {a : ℕ}
    (p : InfinitePlace E → Prop) : GL (Fin a) E →* InfinitePlace E → GL (Fin a) ℂ :=
  MonoidHom.mk' (fun z v ↦ if p v then z.map (Φ v) else transposeGL (z⁻¹.map (star (Φ v))))
    (by simp +contextual [funext_iff, apply_ite, Units.ext_iff])

/-- The matrices of weight `κ` along `extendedEmbedding p`, twisted by the `-m`-th power of the
norm of the determinant. -/
noncomputable def New.Variety.twistedWeylMatrix {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    GL (Fin a) E →* Matrix (WeylIndex (Fin a) κ.1) (WeylIndex (Fin a) κ.1) ℂ where
  toFun z := (∏ σ : E →+* ℂ, σ z⁻¹.val.det) ^ m • weylRep κ.1 κ.2 (extendedEmbedding p z)
  map_one' := by simp
  map_mul' := by simp [prod_mul_distrib, smul_smul, mul_pow]

/-- The representation given by the matrices `twistedWeylMatrix κ p m`. -/
noncomputable def New.Variety.twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (twistedWeylMatrix κ p m)

/-- Let `E` be a CM field with chosen embeddings `Φ v`, let `i : ℚ(i√d₀) →+* E`, and let `s₀` be a
complex embedding of ℚ(i√d₀). Let `p v` mean that `Φ v` extends `s₀`, and consider the
representation `twistedWeylRep κ p m` of `GL_a(E)` given by the matrices `twistedWeylMatrix κ p m`
for the weight `κ`. Then there is one integer `A` such that, for every `x` in `(QuadField d₀)ˣ`, the
scalar matrix `i(x̄)` acts by `s̄₀ x ^ (-A) * s₀ x ^ (-μ)`, where `μ` is `m * a` times the number of
infinite places of `E`. -/
lemma New.Variety.exists_twistedWeylRep_scalar {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [Fact (d₀ % 4 = 3)] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E) (m : ℕ) :
    ∃ A : ℤ, ∀ x : (QuadField d₀)ˣ,
      twistedWeylRep κ (fun v : InfinitePlace E ↦ (Φ v).comp i = s₀) m
          (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
        (star s₀ x ^ (-A) * s₀ x ^ (-(m * a * Core.numInfPlaces E : ℕ) : ℤ)) • 1 := by
  classical
  -- The twist gives `(s₀ x * star s₀ x)⁻¹ ^ μ`, and the weight gives `star s₀ x ^ B`.
  let p (v : InfinitePlace E) : Prop := (Φ v).comp i = s₀
  let ε (v : InfinitePlace E) : ℤ := if p v then 1 else -1
  let B : ℤ := ∑ v, ε v * (a * κ.2 v + ∑ h ∈ range a, h * κ.1 v h)
  set μ : ℕ := m * a * Core.numInfPlaces E with hμ
  refine ⟨μ - B, fun x ↦ ?_⟩
  set z : GL (Fin a) E := GeneralLinearGroup.scalar (Fin a) (star (x.map i)) with hz
  have h_embedding (v : InfinitePlace E) :
      (extendedEmbedding p z v).val = star s₀ x ^ ε v • 1 := by
    by_cases hv : (Φ v).comp i = s₀ <;>
      simp [extendedEmbedding, hz, ε, p, hv, apply_eq_ite_comp_eq i s₀, conjugate_eq_iff_ne,
        smul_one_eq_diagonal, ← map_inv]
  have h_weight : weylRep κ.1 κ.2 (extendedEmbedding p z) = star s₀ x ^ B • 1 :=
    weylRep_of_scalar κ (by simp) h_embedding
  have h_pair (v : InfinitePlace E) :
      starRingEnd ℂ (Φ v (i x)) * starRingEnd ℂ (star (Φ v) (i x)) = s₀ x * star s₀ x := by
    by_cases hv : (Φ v).comp i = s₀ <;>
      simp [hv, apply_eq_ite_comp_eq i s₀, conjugate_eq_iff_ne, mul_comm]
  have h_norm : ∏ σ : E →+* ℂ, starRingEnd ℂ (σ (i x)) =
      (s₀ x * star s₀ x) ^ Core.numInfPlaces E := by
    simp only [prod_embeddings_eq_prod_pairs, h_pair, Finset.prod_const, card_univ]
  have h_twist : (∏ σ : E →+* ℂ, σ z⁻¹.val.det) ^ m = (s₀ x * star s₀ x)⁻¹ ^ μ := by
    -- With `mul_inv_rev`, simp inverts the product in the other order, against the right side.
    simp [hz, prod_pow, h_norm, hμ, -_root_.mul_inv_rev, ← pow_mul, mul_comm, mul_left_comm,
      mul_assoc]
  have h_exponent :
      (s₀ x * star s₀ x)⁻¹ ^ μ * star s₀ x ^ B = star s₀ x ^ (-(μ - B)) * s₀ x ^ (-μ : ℤ) := by
    simp [zpow_sub₀, div_eq_mul_inv, mul_pow, mul_comm, mul_assoc]
  simp only [twistedWeylRep, twistedWeylMatrix, MonoidHom.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, p, h_weight, h_twist, smul_smul, h_exponent]
  simp

/-- Let `i` embed the imaginary quadratic field `QuadField d₀` in `E`, and let `s₀` be a complex
embedding of `QuadField d₀`. The representation `ξ` extends the weight `κ` to `GL (Fin a) E`. The
centre acts through the exponents `A`, with `A s₀ = μ`. The eigenvalues of the test eigenforms with
coefficients in `ξ` occur in the weights `z + μ`, for `z` a jump of `κ` at an embedding over `s₀`
(`New.Variety.OccursInWeight` with the parameter `N + 1`). -/
structure New.Variety.IsCoefficientSystem {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E)
    (ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)) (μ N : ℕ)
    (A : (QuadField d₀ →+* ℂ) → ℤ) : Prop where
  /-- The central exponent at `s₀` is `μ`. -/
  exponent_self : A s₀ = μ
  /-- For unitary `y`, `ξ y` is the action of `ȳ` in weight `κ`. -/
  weightRep_entryConj (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val
  /-- For `x` in `(QuadField d₀)ˣ`, the scalar `x̄` acts by `∏ s, s x ^ (-A s)`. -/
  map_scalar (x : (QuadField d₀)ˣ) :
    ξ (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
      (∏ s : QuadField d₀ →+* ℂ, s x ^ (-A s)) • 1
  /-- The jumps of `κ` at embeddings over `s₀` are at least `-μ`. -/
  jump_add_nonneg {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ) : 0 ≤ z + μ
  /-- Let `z` be a jump of `κ` at `σ` over `s₀`, for the given CM type. Let `Ψ` be any CM type with
  base place `v₀` whose only embedding over `s₀` is `σ`, at `v₀`. Then the eigenvalues of every
  test eigenform of neat level for `Ψ` occur in weight `z + μ`. -/
  occursInWeight {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ)
    [Ψ : CMBase E] (hv₀ : Ψ.Φ v₀ = σ) (hΨ : ∀ v : InfinitePlace E, v ≠ v₀ → (Ψ.Φ v).comp i ≠ s₀)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑) {φ : GL (Fin a) (𝔸f E) → WeylIndex (Fin a) κ.1 → ℂ}
    {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ) :
    OccursInWeight a (N + 1) θ (z + μ).toNat

open scoped _root_.Classical in
/-- The trace of `twistedWeylRep κ p m` at `y⁻¹` is the left side of
`mul_trace_weylRep_eq_prod_rootCoeffEval`: the `m`-th power of the norm of `det y` times the trace
of `weylRep κ.1 κ.2` at the family that is `Φ v y⁻¹` where `p v` holds and the transpose of the
conjugate of `y` elsewhere. -/
lemma New.Variety.trace_twistedWeylRep_inv {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : GL (Fin a) E) :
    (twistedWeylRep κ p m y⁻¹).trace ℂ (WeylIndex (Fin a) κ.1 → ℂ) =
      (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace := by
  change (Matrix.toLin' ((∏ σ : E →+* ℂ, σ y.val.det) ^ m • weylRep κ.1 κ.2 fun v ↦
    if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v))))).trace ℂ _ = _
  rw [trace_toLin'_eq, trace_smul, smul_eq_mul]
end GRHReadable
end


