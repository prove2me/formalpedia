-- Prove2me | Definitions.hex_8a.hex_df.Def_GRHReadableT036
-- name    : GRHReadableT036
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:14:37.959147+00:00
-- url     : https://prove2.me/theorems/8adf65d3-586d-5b4e-8d5b-c12807c88dcf
-- title:
--   Definitions bundle GRHReadableT036 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 168 declarations of that development: 28 definitions, 3 inductive types or structures, 9 instances and 128 theorems. The definitions and types are `GRHReadable.New.DescendsTo`, `GRHReadable.New.Floors.CongrBelow`, `GRHReadable.New.Floors.FloorGroups.floorUnipotent`, `GRHReadable.New.Floors.IsOrthogonalBelow`, `GRHReadable.New.Floors.Place.IsDisintegration`, `GRHReadable.New.Floors.Place.quadricIndex`, `GRHReadable.New.Floors.Place.quadricMeasure`, `GRHReadable.New.Floors.Size`, `GRHReadable.New.Floors.Size.HasMatrixSize`, `GRHReadable.New.Floors.Size.IsHead`, `GRHReadable.New.Floors.Size.vecsOfSize`, `GRHReadable.New.Floors.coordinateBox`, `GRHReadable.New.Floors.hermitianMul`, `GRHReadable.New.Floors.planeSumGram`, `GRHReadable.New.Floors.skewPart`, `GRHReadable.New.Fock.weilDeriv`, `GRHReadable.New.GalSemidirect`, `GRHReadable.New.HasFixedField`, `GRHReadable.New.PadicIntegerRing`, `GRHReadable.New.Parameters.placePerm`, `GRHReadable.New.Period.IsKilledBy`, `GRHReadable.New.Period.crysCocycles`, `GRHReadable.New.Period.hodgeTateMaps`, `GRHReadable.New.Period.jump`, `GRHReadable.New.Space.formSkewPart`, `GRHReadable.New.cayleyTransform`, `GRHReadable.New.cocycleRelations`, `GRHReadable.New.galActionGL`, `GRHReadable.New.labelIdem`, `GRHReadable.New.obeying`, `GRHReadable.New.principalLevel`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Adelic.Unitary.WeakApproximation`, `Lib.Adelic.Witt.WittTheorem`, `Lib.CM.Sigma.Basic`, `Lib.ClassField.HeckeL.EulerProduct`, `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bruhat.QuadricBlocks`, `Lib.DiscreteSeries.Haar.TotalMass`, `Lib.General.Algebra.FittingIdealsAndLengths`, `Lib.General.Algebra.IntegralPowerSeries`, `Lib.General.Analysis.MeanValueAndTaylor`, `Lib.General.LinearAlgebra.HermiteForm`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.Measure.QuadricDisintegration`, `Lib.LocalGL.Green.TauFunctions`, `Lib.LocalGL.Shintani.CosetDescent`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Weil.Construction.FiniteMultiplier`, `Lib.Weil.Fock.Basic`, `New.Derivatives.Field.PrimeDecomposition`, `New.Spanning.Frames.Lengths`, `New.UpperBound.ElementaryDivisors.DefectCount`, `New.UpperBound.ElementaryDivisors.Edges`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT027` and `GRHReadableT028` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050`, `GRHReadableT051`, `GRHReadableT052`, `GRHReadableT053` and `GRHReadableT059`; the statements `GRHReadable.New.DescendsTo.card_mul_classInner`, `GRHReadable.New.exists_isChar_descendsTo_labelChar` and `GRHReadable.New.hasFixedField_iff_ne_one`; the proofs of `GRHReadable.New.labelChar_X_sub_C`, `GRHReadable.New.rankInner_labelChar`, `GRHReadable.New.rankInner_labelChar_mul_constOne`, `GRHReadable.New.rankPart_labelChar` and `GRHReadable.New.skew_greenTau_labelChar_eq_zero`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_24.hex_3e.Def_GRHReadableT027
import Definitions.hex_fb.hex_02.Def_GRHReadableT028

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.compactMean_eq_self _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

namespace New

open _root_.QuotientGroup _root_.GRHReadable.Matrix _root_.Matrix _root_.Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-! ### Gelfand's trick -/

/-- The adjoint of `f` is `g ↦ σ (f g⁻¹)`. Let `O` be a valuation subring of a field `F` and
`K = GL n O` in `GL n F`. Let `π`, `π'` be representations of `GL n F` over a commutative semiring
`A` on `W`, `W'`. For `f : GL n F → A`, `heckeFun π K f` is the operator `∑ f g • π g` over
representatives `g` of the cosets `g K`. Let `f` be left and right `K`-invariant and supported on
finitely many cosets `g K`. Let `B` be a `GL n F`-invariant pairing of `W` with `W'` that is
`σ`-semilinear in the first argument and linear in the second, and let `v`, `v'` be vectors fixed by
`K`. Then (a) `g ↦ σ (f g⁻¹)` is again left and right `K`-invariant and supported on finitely many
cosets, and (b) `B (heckeFun π K f v) v' = B v (heckeFun π' K (g ↦ σ (f g⁻¹)) v')`. -/
lemma IsHeckeFunction.heckeFun_adjoint (hf : IsHeckeFunction (intGL n O.toSubring) f) {σ : A →+* A}
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'}
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring))
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y)
    (hv' : v' ∈ levelSpace π' (intGL n O.toSubring)) :
    letI K : Subgroup (GL n F) := intGL n O.toSubring
    IsHeckeFunction K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      B (heckeFun π K f v) v' = B v (heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v') := by
  -- `invTransposeGL` permutes the cosets `g K` and sends `g` into `K g⁻¹ K`, so the
  -- `invTransposeGL g` serve as representatives in the sum for the adjoint.
  obtain ⟨hf_fin, hf_inv⟩ := hf
  set K : Subgroup (GL n F) := intGL n O.toSubring
  have transpose_term_eq (g : GL n F) :
      f (invTransposeGL g)⁻¹ = f g ∧ B v (π' (invTransposeGL g) v') = B (π g v) v' := by
    obtain ⟨k, hk, hg⟩ : ∃ k ∈ K, invTransposeGL g = invTransposeGL k * g⁻¹ * k := by
      simpa using exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g⁻¹
    have hk' : invTransposeGL k ∈ K := (invTransposeGL_mem_intGL k).2 hk
    -- Move `invTransposeGL k` and `g⁻¹` to the left side of `B`; `k` fixes `v'` and
    -- `(invTransposeGL k)⁻¹` fixes `v`.
    have move (g : GL n F) (x : W) (y : W') : B x (π' g y) = B (π g⁻¹ x) y := by simp [← hB g⁻¹ x]
    have fix_v : π (invTransposeGL k)⁻¹ v = v := by
      simpa using mem_levelSpace.1 hv ⟨_, inv_mem hk'⟩
    have fix_v' : π' k v' = v' := by simpa using mem_levelSpace.1 hv' ⟨k, hk⟩
    exact ⟨by simp [hg, hf_inv, hk, hk'],
      by simp only [hg, map_mul, Module.End.mul_apply, fix_v', move, fix_v, inv_inv]⟩
  obtain ⟨adjoint_finite, sum_eq⟩ : HasFiniteCosets K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v' = ∑ q ∈ hf_fin.toFinset,
        σ (f (invTransposeGL q.out)⁻¹) • π' (invTransposeGL q.out) v' :=
    heckeFun_eq_sum_pullback (by simp [hf_inv]) hv' hf_fin.toFinset invTransposeGL
      (fun g _ ↦ ⟨invTransposeGL.symm g, by simp⟩)
      (fun a b ↦ by rw [← map_inv, ← map_mul, invTransposeGL_mem_intGL])
      (by simp +contextual [transpose_term_eq])
  refine ⟨⟨adjoint_finite, fun g k hk ↦ by simp [hf_inv, hk]⟩, ?_⟩
  simp [sum_eq, heckeFun_eq_sum_toFinset hf_fin, transpose_term_eq]

end New

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

section UnimodularForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

/-! ### Congruence subgroups and unimodular forms -/

namespace IsUnimodular

/-- Let J be unimodular (hermitian and in GL_n(R)) over a conjugation-stable subring R, and let
u ∈ R be a unit of A. An isometry x of J with u⁻¹(x − 1) integral lies in the principal congruence
subgroup of level u. -/
lemma mem_unitaryLevel [IsStarStable R] (hJ : IsUnimodular R J) (hu : u.val ∈ R)
    (h_cong : IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1))) :
    x ∈ unitaryLevel R u J := by
  obtain ⟨hJ_det, hJ_inv⟩ := hJ.isUnit_det_and_isIntMatrix_inv
  have hx_int : IsIntMatrix R (x.val : Matrix n n A) := by
    simpa [← Units.smul_def] using (h_cong.smul hu).add .one
  -- Since `x` is an isometry, its inverse is a product of integral matrices.
  have hx_inv_eq : (x.val⁻¹).val = J⁻¹ * ((x.val : Matrix n n A)ᴴ * J) := by
    simp [← U.form_mul_inv_eq, hJ_det]
  refine mem_unitaryLevel_def.2 ⟨mem_intGL.2 ⟨hx_int, ?_⟩, h_cong⟩
  rw [hx_inv_eq]
  exact hJ_inv.mul (hx_int.conjTranspose.mul hJ.isIntMatrix)

end IsUnimodular

end UnimodularForms

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

variable [DecidableEq n]

/-- If `b M a` has entries in `R` for some `a` in GL_n(R) and `b` in GL_m(R), then so has
`M = b⁻¹ (b M a) a⁻¹`. -/
lemma IsIntMatrix.of_intGL_mul_mul [Fintype m] [DecidableEq m] {a : GL n A} {b : GL m A}
    (ha : a ∈ intGL n R) (hb : b ∈ intGL m R) (h_int : IsIntMatrix R (b.val * M * a.val)) :
    IsIntMatrix R M := by
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc b⁻¹.val, -coe_units_inv] using
    hb.isIntMatrix_inv.mul (h_int.mul ha.isIntMatrix_inv)

/-- For a ring homomorphism π : R → B, a ∈ GL_n(R), b ∈ GL_m(R) and an m × n matrix M over A, the
value of `New.liftIntegralFn` π f (the function that is f(πS) at integral S, else 0) at bMa equals
the value at M of the lift of S ↦ f(π(b)Sπ(a)). -/
lemma liftIntegralFn_mul {B : Type*} [CommRing B] (π : R →+* B) [Fintype m] [DecidableEq m]
    (f : Matrix m n B → ℂ) (a : GL n R) (b : GL m R) :
    liftIntegralFn π f ((b.map R.subtype).val * M * (a.map R.subtype).val) =
      liftIntegralFn π (fun S : Matrix m n B ↦ f ((b.map π).val * S * (a.map π).val)) M := by
  by_cases hM : IsIntMatrix R M
  · -- An integral `M` comes from a matrix over `R`, and both `R.subtype` and `π` respect products.
    obtain ⟨M₀, rfl⟩ : ∃ M₀ : Matrix m n R, M = M₀.map R.subtype :=
      ⟨of fun i j ↦ ⟨M i j, hM i j⟩, rfl⟩
    simp only [GeneralLinearGroup.val_map_apply, ← Matrix.map_mul, liftIntegralFn_map_subtype]
  · -- If `M` is not integral, neither is `b M a`, so both sides are `0`.
    rw [liftIntegralFn_of_not_isIntMatrix π _ hM, liftIntegralFn_of_not_isIntMatrix π _]
    exact fun h_int ↦ hM (h_int.of_intGL_mul_mul ⟨a, rfl⟩ ⟨b, rfl⟩)

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

namespace New

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

variable [StarRing R] {J : Matrix n n R}

omit [DecidableEq n] in
lemma HasLeftInv.of_isUnit_gram (h_gram : IsUnit (Xᴴ * J * X)) : HasLeftInv X :=
  ⟨h_gram.unit⁻¹.val * (Xᴴ * J), by rw [Matrix.mul_assoc, h_gram.val_inv_mul]⟩

end Witt

end New

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

section WittAdelic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

namespace New

variable {E n k : Type*} [Field E] [NumberField E] [IsCMField E]
variable [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

omit [DecidableEq n] [Fintype k] in
/-- A matrix that is primitive over the subring `O` (it and some left inverse have entries in `O`)
comes from a left invertible matrix over the ring `O`. -/
lemma IsPrimitiveMatrix.exists_map_subtype_eq {R : Type*} [CommRing R] {O : Subring R}
    {X : Matrix n k R} (h : IsPrimitiveMatrix O X) :
    ∃ Y : Matrix n k O, HasLeftInv Y ∧ Y.map O.subtype = X := by
  -- Read `X` and its left inverse `L` as matrices over `O`.
  obtain ⟨hX, L, hL, hLX⟩ := h
  obtain ⟨X', rfl⟩ : ∃ X' : Matrix n k O, X'.map O.subtype = X := ⟨fun i j ↦ ⟨X i j, hX i j⟩, rfl⟩
  obtain ⟨L', rfl⟩ : ∃ L' : Matrix k n O, L'.map O.subtype = L := ⟨fun i j ↦ ⟨L i j, hL i j⟩, rfl⟩
  have h_map : (L' * X').map O.subtype = (1 : Matrix k k O).map O.subtype := by
    rw [Matrix.map_mul, hLX, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨X', ⟨L', map_injective O.subtype_injective h_map⟩, rfl⟩

/-- For left invertible matrices `X`, `Y` over the ring `Ô E` of integral finite adeles of a CM
field `E` with `Xᴴ X = Yᴴ Y`, some invertible `a` sends `X` to `Y` while its adjoint sends `Y`
to `X`. -/
lemma exists_isUnit_mul_eq_and_conjTranspose_mul_eq {X Y : Matrix n k (Ô E)} (hX : HasLeftInv X)
    (hY : HasLeftInv Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ a : Matrix n n (Ô E), IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  obtain ⟨L, hL : L * X = 1⟩ := hX
  obtain ⟨M, hM : M * Y = 1⟩ := hY
  -- `a₀` has both properties; it is corrected to a unit by a term that kills `X` and whose
  -- adjoint kills `Y`
  let a₀ : Matrix n n (Ô E) := Y * L + Mᴴ * Xᴴ * (1 - X * L)
  have ⟨ha₀_X, ha₀_Y⟩ : a₀ * X = Y ∧ a₀ᴴ * Y = X := by
    simp [a₀, hL, hM, h_gram, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  obtain ⟨c, hc⟩ := exists_isUnit_add_Ô a₀ (Lᴴ * Yᴴ) (X * M)
  refine ⟨a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀), hc, ?_, ?_⟩
  · simp [ha₀_X, hM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  · simp [ha₀_Y, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]

/-- Witt's theorem over the ring `Ô E` of integral finite adeles of a CM field `E` that contains a
primitive root of unity of order 5040: two `n × k` matrices `X`, `Y` with entries in `Ô E`, left
inverses over `Ô E` and `Xᴴ X = Yᴴ Y` satisfy `g X = Y` for some `g` in `stdLevel E n`, the group of
`g` in `GL_n(Ô E)` with `gᴴ g = 1`.

An integral variant of Witt's extension theorem for hermitian forms. It treats only the standard
form, not a general invertible hermitian matrix. -/
lemma witt_Ô [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX : IsPrimitiveMatrix (Ô E) X) (hY : IsPrimitiveMatrix (Ô E) Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  -- Over `Ô E`, find an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. Then `aᴴ * a` fixes `X`,
  -- so does its orthonormal frame `T`, and `a * T` is unitary and sends `X` to `Y`.
  obtain ⟨X, hX_inv : HasLeftInv X, rfl⟩ := hX.exists_map_subtype_eq
  obtain ⟨Y, hY_inv : HasLeftInv Y, rfl⟩ := hY.exists_map_subtype_eq
  have h_gram' : Xᴴ * X = Yᴴ * Y := by simpa [← ext_iff, mul_apply, Subtype.ext_iff] using h_gram
  obtain ⟨a, ha_unit, ha_X, ha_Y⟩ :=
    exists_isUnit_mul_eq_and_conjTranspose_mul_eq hX_inv hY_inv h_gram'
  -- the frame `T` of the hermitian unit `aᴴ * a` is `1` modulo `aᴴ * a - 1`, which kills `X`
  obtain ⟨T, W, hT : T = 1 + W * (aᴴ * a - 1), hT_frame : Tᴴ * (aᴴ * a) * T = 1⟩ :=
    exists_orthonormal_frame_Ô (b := aᴴ * a) (by simp [isUnit_conjTranspose, ha_unit]) (by simp)
  have hT_X : T * X = X := by
    simp [hT, ha_X, ha_Y, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  let g : U (1 : Matrix n n (Ô E)) :=
    U.of isUnit_one (a * T) (by simpa [mul_assoc] using hT_frame)
  refine ⟨U.map (Ô E).subtype (by simp) (by simp) g, ⟨g.val, rfl⟩, ?_⟩
  change (a * T).map (Ô E).subtype * X.map (Ô E).subtype = Y.map (Ô E).subtype
  rw [← Matrix.map_mul, Matrix.mul_assoc, hT_X, ha_X]

/-- Witt's theorem for orthonormal frames over the ring `Ô E` of integral finite adeles of a CM
field `E` that contains a primitive root of unity of order 5040: if the matrices `X` and `Y` over
the finite adeles `𝔸f E` have entries in `Ô E` and Gram matrix `1` for the hermitian form with
matrix `1`, then `g * X = Y` for some `g` in `stdLevel E n`, the group of `g` in `GL_n(Ô E)` with
`gᴴ g = 1`. -/
lemma witt_Ô_of_orthonormal [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX_gram : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1)
    (hY_gram : Yᴴ * (1 : Matrix n n (𝔸f E)) * Y = 1)
    (hX_int : IsIntMatrix (Ô E) X) (hY_int : IsIntMatrix (Ô E) Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  rw [Matrix.mul_one] at hX_gram hY_gram
  have h_prim {Z : Matrix n k (𝔸f E)} (h_int : IsIntMatrix (Ô E) Z) (h_gram : Zᴴ * Z = 1) :
      IsPrimitiveMatrix (Ô E) Z :=
    ⟨h_int, Zᴴ, fun i j ↦ star_mem_Ô (h_int j i), h_gram⟩
  exact witt_Ô (h_prim hX_int hX_gram) (h_prim hY_int hY_gram) (hX_gram.trans hY_gram.symm)

end New

end WittAdelic

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

namespace New

section FrameAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.Function _root_.GRHReadable.New.BesselIndex

variable {A : Type*} [CommRing A] {𝔰 : Shape}
variable {T : 𝔰.Form A} [StarRing A]
variable {x x' γ : T.G}

/-- An element `x` of the block unitriangular group `New.Shape.Form.besselU` acts on the frame
(e₁, …, e_ϱ, z) by an upper unitriangular matrix: `frameMatrix x`, the submatrix of `x` on the
frame, agrees with the identity on and below the diagonal. -/
lemma frameMatrix_unitriangular (hx : x ∈ T.besselU) (a b : Fin (𝔰.ϱ + 1)) (hba : b ≤ a) :
    frameMatrix x a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b := by
  simpa [frameMatrix, Matrix.one_apply, besselFrame_injective.eq_iff] using
    mem_besselU.1 hx (𝔰.besselFrame a) (𝔰.besselFrame b) (by simpa [level_besselFrame] using hba)

/-- Let `T.G` be the unitary group of the split form `T.splitGram` on the basis e₁, …, e_ϱ, x_i
(i ∈ κ), z, e*₁, …, e*_ϱ, indexed by `𝔰.BesselIndex`. Let `x'` lie in the Bessel unipotent group
`T.besselU` of isometries that are block upper unitriangular for the levels, with identity middle
block. In the middle rows and the rows e*₁, …, e*_ϱ (the rows `inr i`), and in every column other
than those of e*₁, …, e*_ϱ (the indices `eStar a`), the entries of `x'` are those of the identity
matrix. -/
lemma apply_inr_of_mem_besselU (hx' : x' ∈ T.besselU) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ)
    (j : 𝔰.BesselIndex) (hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a) :
    (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (inr i) j = if inr i = j then 1 else 0 := by
  have h_level : level j ≤ 𝔰.ϱ := by
    rcases j with a | c | a <;> simp_all [level]
  simpa [Matrix.one_apply] using mem_besselU.1 hx' (inr i) j (h_level.trans (le_level_inr i))

/-- An element `x'` of the block unitriangular group `New.Shape.Form.besselU` maps the frame
(e₁, …, e_ϱ, z) into its span. So the frame columns of `M * x'` are those of `M` times
`frameMatrix x'`, the submatrix of `x'` on the frame. The rows of `M` are indexed by an arbitrary
type `m`, and `e : n → m` selects any family of them. -/
lemma submatrix_mul_besselFrame {m n : Type*} (hx' : x' ∈ T.besselU)
    (M : Matrix m 𝔰.BesselIndex A) (e : n → m) :
    (M * (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)).submatrix e 𝔰.besselFrame =
      M.submatrix e 𝔰.besselFrame * frameMatrix x' := by
  -- The rows `inr i` of `x'` vanish in the frame columns, except for a `1` at `𝔰.z`.
  ext i b
  induction b using lastCases <;>
    simp [sum_univ_castSucc, apply_inr_of_mem_besselU hx', Matrix.mul_apply, frameMatrix]

/-- The submatrix on the frame (e₁, …, e_ϱ, z) is multiplicative when the right factor lies in the
block unitriangular group `New.Shape.Form.besselU`. -/
lemma frameMatrix_mul (hx' : x' ∈ T.besselU) :
    frameMatrix (x * x') = frameMatrix x * frameMatrix x' := by
  simpa [frameMatrix] using
    submatrix_mul_besselFrame hx' (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) 𝔰.besselFrame

end FrameAction

end New

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal levels and levels defined by reductions in the finite adelic unitary group

Let G_f = `New.Gf` be the finite adelic unitary group of the CM field E. Let Ô = `New.Ô` be the
integral finite adeles of E. Let K₀ = `New.stdLevel` be the elements of G_f lying in GL_n(Ô). This
file studies open subgroups (levels) of K₀ of two kinds. The first is the principal level of a
nonzero integer a of E. It consists of the g in K₀ with all entries of g - 1 in aÔ. The second is
the level `New.levelOf w H` of the elements whose reductions at a family of places w_i lie in a
subgroup H. If the places are finitely many, distinct, and none is conjugate to any w_j, then
reduction is onto the product. For a character χ of H, the vectors on which this level acts through
reduction and χ carry an action of the groups that normalise H and fix χ.

## Main definitions and results

* `New.exists_congruenceGL_subset`: every neighbourhood of `1` in `GL n` of the finite adeles
  contains a principal congruence subgroup of integer level. Here `New.Ô` is the ring of integral
  finite adeles, and `New.congruenceGL I id` is the group of matrices in `GL n` of it that are `1`
  modulo `I`.
* `New.principalLevel`, `New.isOpen_principalLevel`: the principal level of an integer a, open for
  a ≠ 0.
* `New.levelOf`: the k in K₀ whose reductions at a family of places w_i lie in a subgroup H of ∏
  GL_n(k_{w_i}); it is open for a finite family (`New.isOpen_levelOf`).
* `New.exists_reduceFamily_eq`, `New.relIndex_levelOf`: if the w_i are finitely many, distinct, and
  none is conjugate to a w_j, reduction is onto the product and the level has index [∏ GL_n : H].
* `New.relIndex_principalLevel_le`: the index of the principal level of `a ≠ 0` is at most
  `N(a) ^ (n ^ 2)`, where `N(a)` is the norm of `a`.
* `New.levelRep`: a group that normalises `H` and fixes `χ` acts on the vectors on which the level
  `New.levelOf w H` acts through reduction and `χ`.

Notions from other files:
* `New.Gf.atPlace`, `New.stdLevel.reduceAt`: The component at w of an element of G_f, and the
  reduction modulo w of an element of K₀. Elements of `trivialOn n P` have component 1 at each place
  in P.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.levelSpace`: The vectors v with π(k)v = χ(k)v for all k in the level.

## Relation to the literature

Known result: Congruence subgroups and level structures of adelic groups. Here levels are preimages
of subgroups of the reductions at a family of places, or principal levels of a global modulus, in
the unitary group of the identity form. Source: V. Platonov, A. Rapinchuk, Algebraic groups and
number theory, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.
-/

noncomputable section

/-! ## Principal congruence subgroups in adelic GL_n -/

/-- Every neighbourhood of `1` in `GL n` of the finite adeles of `E` contains a principal congruence
subgroup. This is the group `New.congruenceGL` of level `M` times the integral finite adeles
`New.Ô E`, for some nonzero natural number `M`. -/
lemma New.exists_congruenceGL_subset {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n]
    [DecidableEq n] {s : Set (GL n (𝔸f E))} (hs : s ∈ nhds 1) :
    ∃ M : ℕ, M ≠ 0 ∧
      ∀ g : GL n (𝔸f E), g ∈ congruenceGL (Ô E ∙ (M : 𝔸f E)) (id : n → n) → g ∈ s := by
  -- Along the filter `l` on `ℕ` for which the levels `M • Ô` shrink to `0`, the congruence
  -- subgroups eventually lie in `s` (`eventually_congruenceGL_subset`); and `M ≠ 0` frequently,
  -- because every neighbourhood of `0` contains some `M • Ô` with `M ≠ 0`.
  let l : Filter ℕ :=
    Filter.comap (fun M : ℕ ↦ (↑(Ô E ∙ (M : 𝔸f E)) : Set (𝔸f E))) (nhds 0).smallSets
  have h_freq : ∃ᶠ M in l, M ≠ 0 := by
    refine ((nhds 0).hasBasis_smallSets.comap _).frequently_iff.2 fun U hU ↦ ?_
    obtain ⟨M, hM, hMU⟩ := mem_nhds_zero_finAdele_iff.1 hU
    refine ⟨M, fun x hx ↦ ?_, hM⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simpa [Subring.smul_def, mul_comm] using hMU a a.2
  exact (h_freq.and_eventually (eventually_congruenceGL_subset Filter.map_comap_le hs)).exists

namespace New

/-!
## Reduction at places, principal levels and levels defined by reductions

`star w` is the complex conjugate place; `New.ofSplitPlace` puts a matrix of GL_n(E_w) into G_f at a
place w ≠ `star w`, with component 1 away from w and `star w`.
-/

section Levels

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Valued _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {w : FinPlace E} {a b : 𝓞 E}

/-! ### Reduction of GL_n and divisibility in the integral finite adeles -/

lemma isUnit_algebraMap_finAdele (ha_ne : a ≠ 0) : IsUnit (a : 𝔸f E) :=
  (RingOfIntegers.coe_ne_zero_iff.2 ha_ne).isUnit.map (algebraMap E (𝔸f E))

variable [IsCMField E] (n a) {f : Ô E →+* S}

/-- An element g of K₀ = `stdLevel E n` maps to 1 under the entrywise homomorphism
`stdLevel.map n f` if and only if f kills every entry of g - 1, read in Ô. -/
lemma stdLevel.map_eq_one {g : stdLevel E n} :
    map n f g = 1 ↔ ∀ i j : n,
      f (⟨(g.val.val : Matrix n n (𝔸f E)) i j, mem_stdLevel.mp g.2 i j⟩ -
        ⟨(1 : Matrix n n (𝔸f E)) i j, mem_stdLevel.mp (one_mem (stdLevel E n)) i j⟩) = 0 :=
  intGL.map_eq_one

/-! ### Principal levels -/

/-- The principal level K(a) for an integer a of E is the subgroup of g in K₀ = `New.stdLevel` such
that every entry of g - 1 is a·y for some y in Ô. It is the principal congruence subgroup
`New.congruenceGL` of level aÔ intersected with G_f, here the unitary group `U 1` of the identity
form, a subgroup of GL_n of the finite adeles; `Subgroup.copy` only restates the carrier so that
membership unfolds to the displayed condition. -/
def principalLevel : Subgroup (Gf E n) :=
  Subgroup.copy ((congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a) id).subgroupOf (U 1))
    {g ∈ stdLevel E n | ∀ i j : n, ∃ y ∈ Ô E,
      ((g.val : Matrix n n (𝔸f E)) - 1) i j = algebraMap (𝓞 E) (𝔸f E) a * y}
    (by aesop (add simp congruenceGL))

variable {n a}

/-- An element g of G_f is in the principal level of a if and only if it lies in K₀ = `stdLevel E n`
and every entry of g - 1 is a times an element of Ô. -/
lemma mem_principalLevel {g : Gf E n} :
    g ∈ principalLevel n a ↔ g ∈ stdLevel E n ∧ ∀ i j : n, ∃ y ∈ Ô E,
      ((g.val : Matrix n n (𝔸f E)) - 1) i j = algebraMap (𝓞 E) (𝔸f E) a * y := Iff.rfl

/-- If f : Ô → S kills the integer a, then an element k of the principal level of a maps to 1 in
GL_n(S) under entrywise application of f. -/
lemma map_eq_one_of_mem_principalLevel {k : Gf E n} (hk : k ∈ principalLevel n a) (ha : f a = 0) :
    stdLevel.map n f ⟨k, hk.1⟩ = 1 := by
  -- Each entry of `k - 1` is a multiple of `a`, which `f` kills.
  refine (map_eq_one n).2 fun i j ↦ (RingHom.ker f).mem_of_dvd ?_ ha
  obtain ⟨y, hy, h_entry⟩ := (mem_principalLevel.1 hk).2 i j
  exact ⟨⟨y, hy⟩, Subtype.ext h_entry⟩

omit [IsCMField E] in
/-- For a nonzero integer a, the congruence subgroup of GL_n of the finite adeles of level aÔ is
open. -/
lemma Variety.isOpen_congruenceGL_span (ha_ne : a ≠ 0) :
    (congruenceGL (Ô E ∙ (a : 𝔸f E)) (id : n → n)).IsOpen := by
  refine isOpen_congruenceGL isOpen_Ô ?_
  -- `a Ô` is the image of the open set `Ô` under multiplication by the unit `a` of `𝔸f E`.
  have h_image : ((Ô E ∙ (a : 𝔸f E) : Submodule (Ô E) (𝔸f E)) : Set (𝔸f E)) =
      (fun x : 𝔸f E ↦ (a : 𝔸f E) • x) '' (Ô E : Set (𝔸f E)) := by aesop
  rw [h_image]
  exact (isUnit_algebraMap_finAdele ha_ne).isOpenMap_smul _ (isOpen_Ô (E := E))

lemma isOpen_principalLevel (ha_ne : a ≠ 0) : (principalLevel n a).IsOpen := by
  rw [principalLevel, copy_eq]
  exact (Variety.isOpen_congruenceGL_span ha_ne).preimage_val

lemma principalLevel_le_stdLevel : principalLevel n a ≤ stdLevel E n := fun _ hg ↦ hg.1

instance instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat [Fact (a ≠ 0)] : IsLevel (principalLevel n a) where
  le := principalLevel_le_stdLevel
  isOpen := isOpen_principalLevel Fact.out

lemma principalLevel_le_of_dvd (hab : a ∣ b) : principalLevel n b ≤ principalLevel n a := by
  obtain ⟨c, rfl⟩ := hab
  refine fun x ⟨hx, h_cong⟩ ↦ ⟨hx, fun i j ↦ ?_⟩
  obtain ⟨y, hy, h_entry⟩ := h_cong i j
  exact ⟨c * y, mul_mem (algebraMap_mem_Ô.2 c.2) hy, by simp [h_entry, mul_assoc]⟩

/-- Every neighbourhood of 1 in G_f contains the principal level `New.principalLevel` of some
nonzero natural number M. -/
lemma exists_principalLevel_subset {s : Set (Gf E n)} (hs : s ∈ nhds 1) :
    ∃ M : ℕ, M ≠ 0 ∧ (principalLevel n (M : 𝓞 E) : Set (Gf E n)) ⊆ s := by
  -- `s` contains the trace on the unitary group of a neighbourhood of `1` in `GL n`.
  obtain ⟨t, ht, h_sub⟩ := (mem_nhds_induced _ _ _).1 hs
  obtain ⟨M, hM, h_cong⟩ := exists_congruenceGL_subset ht
  refine ⟨M, hM, fun g hg ↦ h_sub (h_cong _ ?_)⟩
  rw [principalLevel, copy_eq] at hg
  simpa using mem_subgroupOf.1 hg

instance instNonarchimedeanGroupGf : NonarchimedeanGroup (Gf E n) where
  is_nonarchimedean _ hs :=
    let ⟨M, hM, h_sub⟩ := exists_principalLevel_subset hs
    ⟨⟨principalLevel n M, isOpen_principalLevel (mod_cast hM)⟩, h_sub⟩

/-! ### Reduction of an element with given component -/

end Levels

/-! ### Levels cut out by reductions at a family of places -/

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

section CongruenceLevel

open _root_.GRHReadable.Nat _root_.Nat _root_.Circle _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  {a b : 𝓞 E} {ι : Type*} [Fintype ι] {w : ι → FinPlace E}

/-- For a finite commutative ring R, the group GL_n(R) has at most |R|^(n²) elements. -/
lemma card_GL_le (R : Type*) [CommRing R] [Finite R] :
    Nat.card (GL n R) ≤ Nat.card R ^ Fintype.card n ^ 2 :=
  (card_le_card_of_injective (β := Matrix n n R) _ Units.val_injective).trans_eq
    (by simp [Matrix, card_pi, sq, pow_mul])

/-- Let `a` vanish to order one at each place that contains it. Then `a` divides `y ∈ Ô` if and only
if the reduction `reduceAt w y` of `y` modulo w is `0` for every place w that contains `a`. -/
lemma dvd_iff_reduceAt_eq_zero
    (h_val : ∀ {v : FinPlace E}, a ∈ v.asIdeal → v.intValuation a = WithZero.exp (-1)) (y : Ô E) :
    (a : Ô E) ∣ y ↔ ∀ w : FinPlace E, a ∈ w.asIdeal → reduceAt w y = 0 := by
  -- Both sides are conditions place by place: `a ∣ y` says `v(y_u) ≤ v_u(a)` for all `u`, the right
  -- side says `v(y_u) < 1` for the places `u` containing `a`.
  have h_local (u : FinPlace E) :
      Valued.v (y.1 u) ≤ u.valuation E (a : E) ↔ (a ∈ u.1 → Valued.v (y.1 u) < 1) := by
    by_cases ha : a ∈ u.1
    · -- here `v_u(a) = exp (-1)`, and `x ≤ exp (-1)` means `x < 1`
      simp [ha, u.valuation_of_algebraMap, h_val ha, ← WithZero.lt_mul_exp_iff_le,
        ← WithZero.exp_add]
    · -- here `v_u(a) = 1`, and `y` is integral
      simp [ha, u.valuation_of_algebraMap, u.intValuation_eq_one_iff.2 ha, mem_Ô.1 y.2]
  simp [exists_eq_mul_iff_v_le, reduceAt_eq_zero, h_local, dvd_def, Subtype.ext_iff]

/-- For distinct places w_i, an integer x of E lies in their product if and only if it lies in
each w_i. -/
lemma mem_prod_finPlace_iff (hw : w.Injective) {x : 𝓞 E} :
    x ∈ ∏ i : ι, (w i).asIdeal ↔ ∀ i : ι, x ∈ (w i).asIdeal := by
  -- Distinct places are coprime, so their product is their intersection.
  rw [prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ hij ↦ (w i).isCoprime_of_ne _ (hw.ne hij)]
  simp

/-- For integers a ≠ 0 and b of E, a divides b in Ô if and only if it does so in 𝓞_E. -/
lemma dvd_iff_Ô (ha_ne : a ≠ 0) : (a : Ô E) ∣ b ↔ a ∣ b := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, map_dvd _⟩
  -- The quotient `b / a ∈ E` equals `y ∈ Ô` in the adeles, so it is an integer.
  have h_int : algebraMap E (𝔸f E) ((a : E)⁻¹ * b) ∈ Ô E := by
    simp_all [← mul_assoc, ← map_mul _ _⁻¹, Subtype.ext_iff]
  exact ⟨⟨(a : E)⁻¹ * b, algebraMap_mem_Ô.1 h_int⟩,
    RingOfIntegers.ext (mul_inv_cancel_left₀ (coe_ne_zero_iff.2 ha_ne) _).symm⟩

/-- For a nonzero integer a of E, the quotient Ô/aÔ has N(a) elements, where N(a) is the absolute
norm of (a). -/
lemma card_Ô_quot_span (ha_ne : a ≠ 0) :
    Nat.card (Ô E ⧸ span {(a : Ô E)}) = absNorm (span {a}) := by
  have h_comap : (span {algebraMap _ (Ô E) a}).comap (algebraMap (𝓞 E) (Ô E)) = span {a} :=
    Ideal.ext (by simp [dvd_iff_Ô ha_ne, mem_span_singleton])
  exact (card_eq_of_bijective _ (bijective_quot_Ô ha_ne h_comap (by simp))).symm

/-- For a CM field `E` and an integer `a` of `E`, the principal level K(a) (the g in K₀ with g -
1 ≡ 0 mod aÔ) is the kernel of reduction K₀ → GL_n(Ô/aÔ). Here K₀ = `stdLevel E n` is G_f ∩ GL_n(Ô),
the stabiliser of Ô^n in the finite adelic unitary group G_f. -/
lemma principalLevel_subgroupOf_stdLevel_eq_ker [IsCMField E] :
    (principalLevel n a).subgroupOf (stdLevel E n) =
      (stdLevel.map n (Ideal.Quotient.mk (span {algebraMap (𝓞 E) (Ô E) a}))).ker := by
  ext g
  -- Both sides say that `a` divides every entry of `g - 1`; `map_sub` would split such an entry.
  simp [mem_subgroupOf, eq_zero_iff_dvd, -map_sub, principalLevel, Subgroup.copy, map_eq_one,
    Matrix.one_apply, dvd_def, Subtype.ext_iff, IsScalarTower.algebraMap_apply (𝓞 E) E (𝔸f E)]

/-- For a nonzero integer a of E, the index of the principal level K(a) in K₀ = `New.stdLevel` is at
most N(a)^(n²). Here N(a) is the absolute norm of (a) and n in the exponent is the size of the index
type. -/
lemma relIndex_principalLevel_le (ha_ne : a ≠ 0) [IsCMField E] :
    (principalLevel n a).relIndex (stdLevel E n) ≤ absNorm (span {a}) ^ Fintype.card n ^ 2 := by
  -- `principalLevel n a` is the kernel of reduction `stdLevel → GL n (Ô / aÔ)`, so the index is the
  -- size of the image; `Ô / aÔ` has `N(a)` elements, so the target has at most `N(a)^(n²)`.
  have : Finite (Ô E ⧸ span {algebraMap (𝓞 E) (Ô E) a}) :=
    finite_of_card_ne_zero (by simpa [card_Ô_quot_span ha_ne])
  rw [relIndex, principalLevel_subgroupOf_stdLevel_eq_ker, index_ker, ← card_Ô_quot_span ha_ne]
  exact (card_le_card_group _).trans (card_GL_le _)

end CongruenceLevel

/-!
## Action on vectors of a level through lifts

* `New.liftResidue`: a chosen lift of an element of the product, supported at the `w i` and their
  conjugates.
* `New.apply_liftResidue_eq`: on vectors of level `levelOf w H` and character `χ` composed with
  reduction, all lifts act alike.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermiteForm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for a valuation domain
`A` with `R = ⊤`. For a field with a valuation into `ℤᵐ⁰`, we bound the entries of matrix products
and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

section Hermite

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

variable [Fintype k]

/-- Transposed Hermite form: if the subring R of A satisfies `New.IsValuationPair` (any u, v in A
are R-multiples of u - e(u - v) for some idempotent e of R), then for a k×n matrix M over A and an
injection ι: k → n, some V in GL_n(R) makes the columns of MV outside the image of ι vanish.

A weaker form of the Hermite normal form, without triangular shape, normalised pivots or
uniqueness. -/
lemma IsValuationPair.exists_mul_clear_cols (hR : IsValuationPair R) (M : Matrix k n A)
    (ι : k ↪ n) :
    ∃ V ∈ intGL n R, ∀ᵉ (a : k) (j ∉ Set.range ι), (M * V.val) a j = 0 := by
  -- The Hermite form of `Mᵀ` gives `U` such that `U⁻¹ * Mᵀ` vanishes off the rows `ι`; transpose.
  obtain ⟨U, hU, D, -, (h_form : Mᵀ = U.val.submatrix id ι * D), -⟩ := hR.hermite ι Mᵀ
  have h_rows : U⁻¹.1 * Mᵀ = (1 : Matrix n n A).submatrix id ι * D := by
    rw [h_form, ← Matrix.mul_assoc, ← U.inv_mul, submatrix_mul _ _ id id ι Function.bijective_id,
      submatrix_id_id]
  refine ⟨transposeGL U⁻¹, by simp_all [mem_intGL, transposeGL], fun a j hj ↦ ?_⟩
  have h_entry : ((1 : Matrix n n A).submatrix id ι * D) j a = 0 := by simp_all [mul_apply, ne_comm]
  simpa [mul_apply, mul_comm] using (congrFun₂ h_rows j a).trans h_entry

end New

end Hermite

/-!
## Integral invertible matrices

A fact on matrices over a field `F` with a valuation `v` into `ℤᵐ⁰`, written multiplicatively
(`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in `GL_n(𝒪[F])`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.WeakApproximation
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

This file concerns the adelic unitary group `New.G E s = G_∞ × G_f` over a CM field `E` (hypothesis
`IsCMField E`; the discreteness instance and the `New.Space` results assume `CMType E` instead,
which makes `E` a CM field), together with the rational points of a hermitian space `V` with signs
`s`. When all signs are `1`, the finite parts of the rational points form a discrete subgroup of
`G_f`.

## Main definitions and results

* `New.G.isClosedEmbedding_adeleMatrix`: sending `g` to its adelic matrix is a closed embedding.
  Hence a map into the group is continuous when its matrix is (`New.G.continuous_iff`), and elements
  with the same matrix are equal (`New.G.ext_adeleMatrix`).
* An instance: for a space `W` whose signs are all `1`, the group `New.Space.Γf` of finite parts of
  the rational points is discrete in `G_f`.
* `New.Space.cayleyMap`: a map from all rational matrices to the rational points, through the Cayley
  transform of a rational skew matrix.
* `New.Space.eventually_tendsto_cayleyMap`: for all but finitely many parameters `c`, the image of
  `A` under this map tends to `g` at a given place as `A + e • B` (`A` rational, `B` adelic) tends
  to `V.toRatCoords g`, if the place kills the adeles `e` and `star e`.
* `New.Space.weak_approximation`: weak approximation. The consequence that a rational translate of a
  finite adelic point is integral above a prime is `New.exists_mul_mem_integralAbove`, in
  `Lib.Adelic.AutomorphicForms.PAdicGauge`.

Notions from other files:
* `New.G E s`: the adelic unitary group for the signs `s`; `New.G.adeleMatrix g` is the `n × n`
  matrix over the adeles of its element `g`.
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
* `New.Space.ratEmbed`, `New.Space.embFin`: `γ ↦ x⁻¹ γ x` from the rational unitary group of `J` to
  `G`, and its finite part; their images are `New.Space.Γ` and `New.Space.Γf`.
* `New.Space.toRatCoords`: `g ↦ x g x⁻¹` from `G` to the adelic unitary group of `J`.

## Relation to the literature

Known result: weak approximation for unitary groups. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 7. Here a hermitian space comes with an adelic frame to a fixed
diagonal form, and this form is the identity at all finite places, so every space of one signature
shares one adelic group.
-/

/-! ## Closed embedding into matrices and discreteness of rational points -/

/-!
## Weak approximation at infinity and finitely many finite places

Let `x` be the point of `V`. Then `V.toRatCoords g = x g x⁻¹` and `V.ratEmbed γ = x⁻¹ γ x`
translate between `New.G` and the unitary group of `V.J`.

The idea: let `γ = V.toRatCoords g` and take a rational `c` with `star c * c = 1` and `1 + c γ`
invertible at the given places. The Cayley transform of `c γ` is skew for `V.J`, rational skew
matrices `u` approach it, and the rational isometries `c⁻¹ (1 - u) (1 + u)⁻¹` approach `γ`; so
their images under `V.ratEmbed` approach `g`. The matrices `u` come from rational matrices that
approach `γ` (`New.Exchange.denseRange_rat_matrix_add`).
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology _root_.Filter _root_.GRHReadable.New.G _root_.GRHReadable.New.Exchange _root_.Function _root_.GRHReadable.New.Gf _root_.RingHom _root_.Algebra

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- A CM field has infinitely many elements `c` with `star c * c = 1`. -/
instance instInfiniteSubtypeMemSubmonoidUnitary : Infinite (unitary E) := by
  -- For `z ≠ star z`, the quotients `star y / y` with `y = k + z`, `k : ℕ`, are pairwise distinct.
  obtain ⟨z, hz⟩ : ∃ z : E, IsUnit (z - star z) := exists_isUnit_sub_star
  -- `1 - (y - star y) * y⁻¹` is `star y / y` for `y ≠ 0` and `1` for `y = 0`.
  have h_mem (y : E) : 1 - (y - star y) * y⁻¹ ∈ unitary E := by
    suffices h : (1 - (star y - y) * (star y)⁻¹) * (1 - (y - star y) * y⁻¹) = 1 by
      simpa [unitary, mul_comm] using h
    grind [star_eq_zero]
  refine .of_injective (fun k : ℕ ↦ ⟨_, h_mem (k + z)⟩) fun k l hkl ↦ ?_
  -- The difference `y - star y = z - star z` is nonzero and does not depend on `k`.
  simpa [hz.ne_zero] using hkl

/-- The Cayley transform `(1 - A) (1 + A)⁻¹` of a square matrix (`0` if `1 + A` is singular). -/
noncomputable def _root_.GRHReadable.New.cayleyTransform {K : Type*} [Field K] (A : Matrix n n K) :
    Matrix n n K :=
  (1 - A) * (1 + A)⁻¹

/-- The Cayley transform is an involution where it is defined: if `2 ≠ 0` in `K` and `1 + A` is
invertible and `C` is the transform of `A`, then `1 + C` is invertible and the transform of `C` is
`A`. -/
lemma _root_.GRHReadable.New.cayleyTransform_cayleyTransform {K : Type*} [Field K] (h_two : (2 : K) ≠ 0)
    {A : Matrix n n K} (hA : (1 + A).det ≠ 0) :
    (1 + cayleyTransform A).det ≠ 0 ∧ cayleyTransform (cayleyTransform A) = A := by
  -- `(1 + C) (1 + A) = 2` and `(1 - C) (1 + A) = 2 A`.
  have h_cancel : cayleyTransform A * (1 + A) = 1 - A := by simp [cayleyTransform, hA]
  have h_add : (1 + cayleyTransform A) * ((2 : K)⁻¹ • (1 + A)) = 1 := by
    rw [mul_smul_comm, one_add_mul, h_cancel, inv_smul_eq_iff₀ h_two, two_smul, add_add_sub_cancel]
  have h_sub : (1 - cayleyTransform A) * ((2 : K)⁻¹ • (1 + A)) = A := by
    rw [mul_smul_comm, one_sub_mul, h_cancel, inv_smul_eq_iff₀ h_two, two_smul, add_sub_sub_cancel]
  exact ⟨(isUnit_det_of_right_inverse h_add).ne_zero,
    by rw [cayleyTransform, inv_eq_right_inv h_add, h_sub]⟩

/-- The two factors of the Cayley transform commute. -/
lemma _root_.GRHReadable.New.cayleyTransform_eq_inv_mul {K : Type*} [Field K] (A : Matrix n n K) :
    cayleyTransform A = (1 + A)⁻¹ * (1 - A) := by
  have h_comm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
  obtain hA | hA := eq_or_ne (1 + A).det 0
  · simp [cayleyTransform, inv_def, hA]
  · calc _ = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by simp [cayleyTransform, hA]
      _ = (1 + A)⁻¹ * (1 - A) := by simp [h_comm, Matrix.mul_assoc, hA]

/-- The Cayley transform of an isometry is skew. Here `B` stands for the conjugate transpose of
`A`: if `B J A = J` with `J` and `1 + A` invertible, then `1 + B` is invertible and the
transforms `A'`, `B'` satisfy `B' J = -J A'`. -/
lemma _root_.GRHReadable.New.cayleyTransform_mul_eq_neg {K : Type*} [Field K] {A B J : Matrix n n K}
    (h_gram : B * J * A = J) (hJ : J.det ≠ 0) (hA : (1 + A).det ≠ 0) :
    (1 + B).det ≠ 0 ∧ cayleyTransform B * J = -(J * cayleyTransform A) := by
  have h_add : (1 + B) * J * A = J * (1 + A) := by simp [add_mul, mul_add, h_gram, add_comm]
  have hB : (1 + B).det ≠ 0 := fun h_zero ↦ by simpa [h_zero, hJ, hA] using congrArg det h_add
  -- Both sides of `h_cross` are `J A - B J`.
  have h_cross : (1 - B) * J * (1 + A) = -((1 + B) * J * (1 - A)) := by
    simp only [sub_mul, add_mul, mul_add, mul_sub, h_gram, one_mul, mul_one]
    abel
  refine ⟨hB, ?_⟩
  calc _ = (1 + B)⁻¹ * ((1 - B) * J * (1 + A)) * (1 + A)⁻¹ := by
        simp [cayleyTransform_eq_inv_mul, ← Matrix.mul_assoc, hA]
    _ = -(J * cayleyTransform A) := by simp [h_cross, cayleyTransform, Matrix.mul_assoc, hB]

/-- Inversion of matrices commutes with maps of fields. -/
lemma _root_.GRHReadable.New.map_nonsing_inv {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix n n K) : A⁻¹.map φ = (A.map φ)⁻¹ := by
  have h_adj : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
  simp [inv_def, map_smul' φ _ _ φ.map_mul, φ.map_det, h_adj]

/-- The Cayley transform commutes with maps of fields. -/
lemma _root_.GRHReadable.New.cayleyTransform_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix n n K) : (cayleyTransform A).map φ = cayleyTransform (A.map φ) := by
  simp [cayleyTransform, map_nonsing_inv, Matrix.map_add, Matrix.map_sub]

/-- The Cayley transform is continuous where `1 + A` is invertible. -/
lemma _root_.GRHReadable.New.continuousAt_cayleyTransform {K : Type*} [NormedField K] {A : Matrix n n K}
    (hA : (1 + A).det ≠ 0) : ContinuousAt cayleyTransform A := by
  have h_eq : (cayleyTransform : Matrix n n K → Matrix n n K) =
      fun X ↦ (1 - X) * ((1 + X).det⁻¹ • (1 + X).adjugate) := by
    ext1 X
    simp [cayleyTransform, inv_def]
  rw [h_eq]
  fun_prop (disch := exact hA)

/-- The part of a rational matrix `C` that is skew for the form `J = V.J`, namely
`(C - J⁻¹ Cᴴ J) / 2`. -/
noncomputable def formSkewPart (C : Matrix n n E) : Matrix n n E :=
  (2 : E)⁻¹ • (C - V.J⁻¹ * Cᴴ * V.J)

/-- If `u` is skew for the form of `V`, `1 + u` is invertible and `star c * c = 1`, then `c⁻¹` times
the Cayley transform of `u` is an isometry of `V`. -/
lemma smul_cayleyTransform_isometry (c : unitary E) {u : Matrix n n E}
    (hu : uᴴ * V.J = -(V.J * u)) (h_det : (1 + u).det ≠ 0) :
    (c.1⁻¹ • cayleyTransform u)ᴴ * V.J * (c.1⁻¹ • cayleyTransform u) = V.J := by
  -- `(1 - u)ᴴ J (1 - u) = (1 + u)ᴴ J (1 + u)`; multiply by the inverse of `1 + u` on both sides.
  have h_gram : (1 - u)ᴴ * V.J * (1 - u) = (1 + u)ᴴ * V.J * (1 + u) := by
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_one, sub_mul, add_mul, hu]
    noncomm_ring
  have hc : c.1⁻¹ * star c.1⁻¹ = 1 := by simp [← mul_inv]
  calc _ = (c.1⁻¹ * star c.1⁻¹) • ((1 + u)⁻¹ᴴ * ((1 - u)ᴴ * V.J * (1 - u)) * (1 + u)⁻¹) := by
        simp [cayleyTransform, smul_smul, Matrix.mul_assoc]
    _ = ((1 + u) * (1 + u)⁻¹)ᴴ * V.J * ((1 + u) * (1 + u)⁻¹) := by
        simp only [hc, h_gram, one_smul, conjTranspose_mul, Matrix.mul_assoc]
    _ = V.J := by simp [h_det]

/-- For a finite set `T` of finite places, multiplying a finite adele `y` by the idempotent
`idem T` (component `1` on `T` and `0` elsewhere) gives the sum over `w ∈ T` of the adeles
`singleAdele w (evalAt w y)` with component `evalAt w y = y w` at `w` and `0` elsewhere. -/
lemma _root_.GRHReadable.New.idem_mul_eq_sum_singleAdele {T : Set (FinPlace E)} (hT : T.Finite) (y : 𝔸f E) :
    idem T * y = ∑ w ∈ hT.toFinset, singleAdele w (evalAt w y) := by
  classical
  refine DFunLike.ext _ _ fun u ↦ ?_
  change evalAt u (idem T * y) = evalAt u (∑ w ∈ hT.toFinset, singleAdele w (evalAt w y))
  have h_single (w : FinPlace E) : singleAdele w (y w) u = if u = w then y u else 0 := by
    obtain rfl | h := eq_or_ne u w <;> simp [*]
  simp [h_single, idem_apply]

/-- Convergence in `G` from convergence place by place: for an adele `a`, `a.1 w` is its component
at an infinite place and `evalAt w a.2` at a finite one. If the matrices of `x i` tend to the
matrix of `g` at every infinite place and at every place of the finite set `S` or conjugate to
one (`S.conjClosure`), then `x i` tends to `g` once the components at all other finite places are
replaced by `1` (`componentOn n S`). -/
lemma _root_.GRHReadable.New.G.tendsto_componentOn {S : Set (FinPlace E)} (hS : S.Finite) {ι : Type*}
    {l : Filter ι} {x : ι → G E s} {g : G E s}
    (h_inf : ∀ w : NumberField.InfinitePlace E,
      Tendsto (fun i : ι ↦ (x i).adeleMatrix.map fun a : 𝔸 E ↦ a.1 w) l
        (𝓝 (g.adeleMatrix.map fun a : 𝔸 E ↦ a.1 w)))
    (h_fin : ∀ w ∈ S.conjClosure,
      Tendsto (fun i : ι ↦ (x i).adeleMatrix.map fun a : 𝔸 E ↦ evalAt w a.2) l
        (𝓝 (g.adeleMatrix.map fun a : 𝔸 E ↦ evalAt w a.2))) :
    Tendsto (fun i : ι ↦ ((x i).1, componentOn n S (x i).2) : ι → G E s) l
      (𝓝 (g.1, componentOn n S g.2)) := by
  -- Matrices converge entry by entry. An entry converges at each infinite place by `h_inf`; its
  -- finite part is cut down to the finitely many places of `S.conjClosure`, where `h_fin` applies.
  let e : 𝔸f E := idem S.conjClosure
  have h_entry_inf (j k : n) : Tendsto (fun i : ι ↦ ((x i).adeleMatrix j k).1) l
    (𝓝 (g.adeleMatrix j k).1) :=
    tendsto_pi_nhds.2 fun w ↦ ((h_inf w).apply_nhds j).apply_nhds k
  have h_entry_fin (j k : n) :
      Tendsto (fun i : ι ↦ e * ((x i).adeleMatrix j k).2) l (𝓝 (e * (g.adeleMatrix j k).2)) := by
    simp only [e, idem_mul_eq_sum_singleAdele hS.conjClosure]
    refine tendsto_finsetSum _ fun w hw ↦ ((continuous_singleAdele w).tendsto _).comp ?_
    exact ((h_fin w (hS.conjClosure.mem_toFinset.1 hw)).apply_nhds j).apply_nhds k
  rw [isClosedEmbedding_adeleMatrix.tendsto_nhds_iff]
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  -- By definition `componentOn n S` is `m ↦ e • m + (1 - e) • 1`.
  let b : 𝔸f E := ((1 - e) • 1 : Matrix n n (𝔸f E)) j k
  change Tendsto (fun i : ι ↦ (((x i).adeleMatrix j k).1, e * ((x i).adeleMatrix j k).2 + b)) l
    (𝓝 ((g.adeleMatrix j k).1, e * (g.adeleMatrix j k).2 + b))
  exact (h_entry_inf j k).prodMk_nhds ((h_entry_fin j k).add_const b)

end New.Space
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

/-- Let `J''` be the block diagonal sum of `J` and `J'` with `J'` invertible. An element `g` of the
unitary group `U J''` of the matrices that preserve the form `J''` is `diag(a, 1)` with `a` in
`U J` if and only if its second block of columns is that of the identity matrix. Here `U.sum h` is
the map `(a, b) ↦ diag(a, b)`. -/
lemma U.mem_range_sum_left {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R} {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'')
    {g : U J''} (hJ' : IsUnit J') :
    (∃ a : U J, sum h (a, 1) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₂ = fromRows 0 1 := by
  subst h
  refine ⟨?_, fun h_cols ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [sum, ← fromCols_fromRows_eq_fromBlocks]
  -- For `g = (A 0; C 1)`, an off-diagonal block of `gᴴ J'' g = J''` says `J' C = 0`, so `C = 0`.
  obtain ⟨A, B, C, D, hg⟩ : ∃ A B C D, g.val.val = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨rfl, rfl⟩ : B = 0 ∧ D = 1 := by
    simpa [hg, ← fromCols_fromRows_eq_fromBlocks, fromRows_ext_iff] using h_cols
  obtain ⟨hA, -, hC⟩ : Aᴴ * J * A + Cᴴ * J' * C = J ∧ Cᴴ * J' = 0 ∧ J' * C = 0 := by
    simpa [hg, fromBlocks_conjTranspose, fromBlocks_multiply] using mem_U.1 g.property
  obtain rfl : C = 0 := by
    rw [← nonsing_inv_mul_cancel_left J' C ((isUnit_iff_isUnit_det _).1 hJ'), hC, Matrix.mul_zero]
  lift A to GL n R using by simpa [hg] using g.val.isUnit
  exact ⟨⟨A, mem_U.2 (by simpa using hA)⟩, Subtype.ext (Units.ext (by simp [sum, hg]))⟩

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

/-! ### Sums, relabelling and moves -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- Let `E` contain a primitive 5040th root of unity and let `e` be a bijection of indices that
carries the signs `s` to `t`. If the space `V` has the same point as the standard space
`New.signedSpace E s` of matrix `diag(s)`, then relabelling `V` along `e` gives the standard space
`New.signedSpace E t`. -/
lemma signedSpace_eq_reindex [HasPrimitiveRoot5040 E] {e : n ≃ m} {h : s ∘ e.symm = t}
    (hV : V.x = (signedSpace E s).x) : signedSpace E t = V.reindex e h := by
  -- A space is determined by its point (`ext`), and the two points have the same entries.
  subst h
  ext : 2
  simp [signedSpace, reindex, hV]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: dimension formula, base points, multipliers

This file treats Appell–Humbert data `(B, χ)` with positive Riemann form `E` for a full lattice
`L` in a finite-dimensional complex space `V`. It proves the convergence of theta series and the
existence of a nonzero theta function. It proves that the square of the dimension of the space of
theta functions equals the index of `L` in its dual lattice, and that the twisted translations by
the dual lattice act irreducibly. It shows that multiples of a positive type have no base point.
It also defines the canonical multiplier and the normalised translations.

## Main definitions and results

* `New.IsAppellHumbert.finrank_sq_eq_relIndex`: for Appell–Humbert data with positive `E`,
  `(dim thetaSpace)² = [dual : L]`, the dimension is positive, and the twisted translations by the
  dual lattice span all endomorphisms of the space of theta functions; so the space is irreducible
  (`New.IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`, `New.IsAppellHumbert.schur_lemma`).
* `New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero`: for Appell–Humbert data with
  positive `E` and `n ≥ 2` the theta functions of type `(n B, χ ^ n)` have no common zero.
* `New.ThetaTori.canonicalMultiplier`, `New.ThetaTori.normalizedShift`: a canonical multiplier
  `exp (πi E(b x, x))` for a linear map `b`, and the twisted translations divided by it, which, for
  Appell–Humbert data and `b` with `E (b u) w = E u w - E u (b w)`, obey a Heisenberg law
  (`New.IsAppellHumbert.normalizedShift_normalizedShift`).

Notions from other files:
* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`.
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`.
* `New.RealComplexForm.dualLattice`: the `v` in `V` with `E(v, l)` an integer for all `l` in `L`.

## Relation to the literature

Frobenius' dimension formula and irreducibility of the theta group. Here the statement is
basis-free, with the square of the dimension equal to the index of the lattice in its dual. It is
proved together with irreducibility from a theta kernel on the torus without a symplectic basis, and
the orthogonality relation and the absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

See also `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

noncomputable section

namespace New

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

/-! ### Convergence of theta series -/

include hp

/-- Let `(B, χ)` be Appell–Humbert data for `L` with positive Riemann form. (a) The translations by
the dual lattice span the endomorphisms of the space of theta functions. (b) The square of its
dimension is the index of `L` in the dual lattice. (c) The dimension is positive.

Known result: Frobenius' dimension formula and irreducibility of the action of the theta group. -/
lemma IsAppellHumbert.finrank_sq_eq_relIndex :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧
    0 < finrank ℂ (B.thetaSpace χ) :=
  ⟨hB.span_range_thetaShiftEnd_eq_top, hB.finrank_thetaSpace_sq, hB.finrank_thetaSpace_pos⟩

end New

/-!
## Multiples of a positive type have no base point

Throughout, `L` is a full lattice in a finite-dimensional complex space `V`, and `(B, χ)` are
Appell–Humbert data for `L` (`New.IsAppellHumbert`) whose Riemann form is positive
(`New.IsPosRiemann`).
-/

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

section WeierstrassP

open _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.GRHReadable.Set _root_.Set _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.New.IsAppellHumbert

open _root_.PeriodPair in
/-- Every complex solution (x, y) of y² = 4x³ − g₂x − g₃ is (℘(z), ℘′(z)) for some z outside the
lattice of L. -/
lemma PeriodPair.exists_weierstrassP_eq_of_cubic (L : PeriodPair) (x y : ℂ)
    (h_cubic : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  -- The theta function `(℘ - x) σ²` for `2 • L.hermitianForm` has a zero, since otherwise the
  -- Riemann form would vanish. Its zero `z` is off the lattice and has `℘ z = x`; then
  -- `℘' z = ± y` by the differential equation of `℘`, and replacing `z` by `-z` fixes the sign.
  have h_theta : L.weierstrassPMulSq L.σ - x • L.σ ^ 2 ∈
      (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) :=
    thetaSpace_two_eq_span_sigma.ge (mem_span_pair.2 ⟨1, -x, by module⟩)
  obtain ⟨z, h_zero⟩ : ∃ z : ℂ, (L.weierstrassPMulSq L.σ - x • L.σ ^ 2) z = 0 := by
    by_contra! h_ne
    -- The Riemann form would then vanish, but it is positive, hence nondegenerate.
    exact IsPosRiemann.nondegenerate.ne_zero (eq_exp_of_ne_zero h_theta h_ne).1
  -- On the lattice `σ z = 0`, so the value there is `σ' z ^ 2 ≠ 0`.
  have hz : z ∉ L.lattice := by
    intro hz_mem
    simp [weierstrassPMulSq_of_mem hz_mem, sigma_eq_zero_iff.2 hz_mem,
      deriv_sigma_ne_zero hz_mem] at h_zero
  have h_wp : ℘[L] z = x := by
    simpa [weierstrassPMulSq_of_notMem hz, hz, sub_eq_zero] using h_zero
  have h_sq : ℘'[L] z ^ 2 = y ^ 2 := by rw [L.derivWeierstrassP_sq z hz, h_wp, h_cubic]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h_pos | h_neg
  · exact ⟨z, hz, h_wp, h_pos⟩
  · exact ⟨-z, by simpa, by simpa, by simp [h_neg]⟩

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.EulerProduct
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

Up to a bounded error, the logarithm of the product is the sum of `a v * q ^ (-s)` over the primes
of degree one (`New.norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one`,
`New.sum_inv_minFac_sq_le_finrank`). Here `New.FinPlace K` is the type of nonzero primes of `𝓞 K`,
`q = v.q` is the absolute norm of `v`, and degree one means that `q` is prime.

Notions from other files:
* `New.locIdele v`: sends `x ∈ K_vˣ` to the finite idele with component `x` at `v` and `1`
  elsewhere; `New.uniformizer v` is a chosen uniformiser of the completion `K_v`.
* `Φ w` (class `New.PlaceEmbedding`): a chosen complex embedding of `K` inducing the infinite
  place `w`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Filter _root_.Topology _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.ContinuousAt _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

variable {a b} {l l' : ℂ}

open _root_.Real

attribute [local simp] _root_.GRHReadable.New.eulerProd_eq_exp
/-- If `‖a v‖ ≤ 1` for all `v` and `s ≥ σ ≥ 2` are real, the Euler product with coefficients `a` is
nonzero at `s`, and the logarithm of its modulus has absolute value at most
`2 * [K : ℚ] * 2 ^ (2 - σ)`. -/
lemma eulerProd_ne_zero_and_abs_log_norm_le (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {σ : ℝ} (hσ : 2 ≤ σ)
    (hs : σ ≤ s) :
    eulerProd a s ≠ 0 ∧ |Real.log ‖eulerProd a s‖| ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
  have hs_one : 1 < s := by linarith
  have h_summable := summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs_one
  -- Each logarithm is at most `2 * q ^ (-σ) ≤ 2 * 2 ^ (2 - σ) / p ^ 2`, as `q ≥ 2` and `p ≤ q` for
  -- the least prime factor `p` of `q`.
  have h_term (v : FinPlace K) :
      ‖log (1 + -(a v * v.q ^ (-s : ℂ)))‖ ≤ 2 * 2 ^ (2 - σ) * (v.q.minFac ^ 2 : ℝ)⁻¹ := by
    have hq : (2 : ℝ) ≤ v.q := mod_cast v.one_lt_q
    have hp : 0 < v.q.minFac := v.q.minFac_pos
    calc _ ≤ 2 * (v.q : ℝ) ^ (-σ) :=
          norm_log_one_add_neg_mul_cpow_le_of_norm_le_one ha (by linarith) hs v
      _ = 2 * v.q ^ (2 - σ) * (v.q ^ 2 : ℝ)⁻¹ := by simp [rpow_sub, v.q_bounds, field, rpow_neg]
      _ ≤ _ := by
        grw [rpow_le_rpow_of_nonpos two_pos hq (sub_nonpos.mpr hσ), Nat.minFac_le v.one_lt_q.le]
  -- Sum over the primes, using `∑ p⁻² ≤ [K : ℚ]`.
  have h_sum : ‖∑' v, log (1 + -(a v * v.q ^ (-s : ℂ)))‖ ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
    refine le_of_tendsto' h_summable.hasSum.norm fun u ↦ ?_
    grw [norm_sum_le, h_term, ← Finset.mul_sum, sum_inv_minFac_sq_le_finrank u, mul_right_comm]
  -- The product is `exp (-z)` for the sum `z` of the logarithms: it is nonzero, and
  -- `|log ‖exp (-z)‖| = |re z| ≤ ‖z‖`.
  rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs_one]
  refine ⟨exp_ne_zero _, ?_⟩
  set z : ℂ := ∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))
  calc |Real.log ‖exp (-z)‖| = |z.re| := by rw [norm_exp, Real.log_exp, neg_re, abs_neg]
    _ ≤ ‖z‖ := abs_re_le_norm z
    _ ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := h_sum

/-- A number field `K` has infinitely many primes of degree one, that is, finite places `w` whose
absolute norm `w.q` is a prime number. -/
lemma frequently_prime_q : ∃ᶠ w : FinPlace K in cofinite, w.q.Prime := by
  -- Otherwise the hypothesis of `HasPrimeDensity.re_le_re` for the constants `1` and `0` holds
  -- vacuously outside a finite set, and it gives `1 ≤ 0`.
  by_contra h_few
  have h_le := (hasPrimeDensity_const (K := K) 1).re_le_re (hasPrimeDensity_const 0)
    ((not_frequently.mp h_few).mono fun _ h_not h_prime ↦ (h_not h_prime).elim)
  norm_num at h_le

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

/-- The group `𝒩_l = H_l ∩ 𝒩_{<l+1}`: the elements of `unipotentBelow (l + 1)` that fix every
basis vector of floor below `l`. -/
def floorUnipotent : Subgroup T.G := T.floorGroup l ⊓ T.unipotentBelow (l + 1)

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-- Every `𝒩_{<l} = unipotentBelow l` lies in the unitriangular group `𝖴`. -/
lemma unipotentBelow_le_besselU : unipotentBelow l ≤ T.besselU := by
  grind [mem_besselU, SetLike.le_def]

/-- Every `𝒩_{<j} = unipotentBelow j` lies in every `Q_l = partialUnitriangularGroup l`. -/
lemma unipotentBelow_le_partialUnitriangularGroup :
    T.unipotentBelow j ≤ partialUnitriangularGroup l :=
  fun _ hg ↦ mem_partialUnitriangularGroup_of_mem_besselU (unipotentBelow_le_besselU hg)

/-- The groups `𝒩_{<j} = unipotentBelow j` increase with `j`. -/
lemma unipotentBelow_le_succ : T.unipotentBelow j ≤ unipotentBelow (j + 1) := by
  grind [SetLike.le_def]

/-! ### Conjugation and projections -/

/-- The fixer `H_l` of the floors below `l` normalises the unitriangular group `𝒩_{<l}` of these
floors. -/
lemma conj_mem_unipotentBelow (hσ : σ ∈ floorGroup l) (hg : g ∈ unipotentBelow l) :
    σ * g * σ⁻¹ ∈ unipotentBelow l :=
  -- `σ⁻¹` is block triangular for the levels that define `unipotentBelow l`.
  have h_tri :
      σ⁻¹.val.val.BlockTriangular fun i : 𝔰.BesselIndex ↦ if floorOf i < l then level i else 𝔰.ϱ :=
    fun _ ↦ by grind [inv_mem hσ, one_apply_ne]
  conj_mem_unitriangular (d := σ⁻¹.val) h_tri hg

/-! ### Leading minors of the products of the frame vectors -/

/-! ### Action on coordinates of vectors -/

/-- For `a < j`, an element `s` of `Q_j` (`partialUnitriangularGroup j`, `j : ℕ`) keeps, under `*ᵥ`,
the coordinate `e*_a` of a `v : 𝔰.BesselIndex → A` that is a vector whose coordinates `e*_b` with
`b < a` vanish. -/
lemma partialUnitriangularGroup_mulVec_eStar (hs : s ∈ partialUnitriangularGroup j) (ha : a < j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < a → v (eStar b) = 0) : (s.val.val *ᵥ v) (eStar a) = v (eStar a) := by
  -- Compare with `1 *ᵥ v` term by term: the rows differ only where `v` vanishes.
  conv_rhs => rw [← one_mulVec v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change s.val (eStar a) k * v k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (eStar a) k * v k
  grind [partialUnitriangularGroup_apply_eStar hs ha k]

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

export Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

/-- If the middle block `T` is hermitian and invertible, so is the whole Gram matrix. -/
instance instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex [h : IsHermitianUnit T] : IsHermitianUnit T.splitGram where
  conjTranspose_eq := by
    simp [splitGram, h.conjTranspose_eq, fromBlocks_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
  isUnit := .of_mul_eq_one _ (splitGram_mul_splitGram_eq_one h.isUnit.mul_val_inv)

/-! ### Elements of `H` and the frame -/

omit [StarRing R] in
/-- A right factor that fixes the basis vectors outside `κ` does not change the image of the
frame. -/
lemma frameImage_mul_of_mem_agreeWithOneOn {g : GL 𝔰.BesselIndex R}
    (hg : g ∈ agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ floorOf j < 𝔰.n) R
      fun _ _ _ hj ↦ Or.inr hj)
    (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
    frameImage (x * g.val) = frameImage x := by
  ext i b
  have h_col (k : 𝔰.BesselIndex) : g.val k (𝔰.besselFrame b) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) k (𝔰.besselFrame b) :=
    hg k _ (floorOf_besselFrame.trans_lt b.is_lt)
  simp [Matrix.mul_apply, h_col, Matrix.one_apply, -Fintype.sum_sum_type]

/-- A right factor in `H` does not change the block on the frame. -/
lemma frameMatrix_mul_besselH (s : T.G) (hh : h ∈ besselH) : frameMatrix (s * h) = frameMatrix s :=
  funext fun i ↦ congrFun (frameImage_mul_of_mem_agreeWithOneOn hh s) (𝔰.besselFrame i)

lemma mem_besselFixer_of_mem_besselU0 (hu : u ∈ besselU0) : u ∈ besselFixer :=
  (mem_inf.1 hu).right

/-- An element of `H` fixes the frame vectors, whose floors are at most `ϱ`. -/
lemma mem_besselFixer_of_mem_besselH (hh : h ∈ besselH) : h ∈ besselFixer := by
  rintro i _ ⟨b, rfl⟩
  exact mem_floorGroup.1 hh i _ (floorOf_besselFrame.trans_lt b.is_lt)

/-- An isometry `s` lies in the Bessel subgroup `besselS` if and only if, for every vector `f_a` of
the frame `(e_0, …, e_{ϱ-1}, z)`, the difference `s f_a - f_a` lies in the span of the earlier frame
vectors. -/
lemma Filling.mem_besselS_iff_frameImage :
    s ∈ besselS ↔
      ∀ (i : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (a : Fin (𝔰.ϱ + 1)),
        a.val ≤ BesselIndex.level i → frameImage s.val.val i a = frameImage 1 i a := by
  rw [mem_partialUnitriangularGroup]
  constructor
  · intro h i a ha
    exact h i (𝔰.besselFrame a) (by rwa [level_besselFrame])
      (Or.inl (by simp [floorOf_besselFrame, level_besselFrame, a.isLt]))
  · intro h i j hji hj
    -- the condition on `j` says that it indexes a frame vector
    obtain ⟨a, rfl⟩ : ∃ a : Fin (𝔰.ϱ + 1), 𝔰.besselFrame a = j := by
      rcases j with a | (a | ⟨⟩) | a
      · exact ⟨a.castSucc, by simp⟩
      · simp [floorOf] at hj
      · exact ⟨Fin.last 𝔰.ϱ, by simp⟩
      · simp [BesselIndex.level] at hj
        lia
    exact h i a (by rwa [level_besselFrame] at hji)

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-- The sum σ of the entries just above the diagonal on the frame is additive on the Bessel
subgroup S. -/
lemma simpleRootSum_mul (hh : h ∈ besselS) (hu : u ∈ besselS) :
    simpleRootSum (h * u) = simpleRootSum h + simpleRootSum u := by
  rw [simpleRootSum, simpleRootSum, simpleRootSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  set x : 𝔰.BesselIndex := 𝔰.besselFrame i.castSucc
  set y : 𝔰.BesselIndex := 𝔰.besselFrame i.succ
  -- In the entry `(x, y)` of the product only the terms with summed index `y` or `x` survive: the
  -- column of `u` vanishes at the other indices of level `> i`, and the row of `h` at those of
  -- level `< i`.
  have h_entry : (h * u).val x y = h.val x y * u.val y y + h.val x x * u.val x y :=
    Fintype.sum_eq_add y x (by grind [level_besselFrame]) (by grind [one_apply_ne])
  have h_diag : h.val x x = 1 := by grind [one_apply_eq (n := 𝔰.BesselIndex) (α := R)]
  have hu_diag : u.val y y = 1 := by grind [one_apply_eq (n := 𝔰.BesselIndex) (α := R)]
  rw [h_entry, h_diag, hu_diag, mul_one, one_mul]

/-! ### Principal congruence subgroups and the factor `H` -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.QuadricDisintegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isClosed_decompGroup _root_.GRHReadable.New.isClosed_inertiaGroup _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures on hermitian quadrics: existence and uniqueness of disintegrations

This file develops measure theory on hermitian quadrics over a "place" `A`. The result is a measure
that is written `Dirac(h(x, x) - Γ) dx` and is determined by the disintegration property. Quadrics
and disintegrations are indexed by skew elements `b`, with `Γ = δ⁻¹ * b` for a skew unit δ.

* `New.Floors.Place`: the data and properties of a place. Here `skewMeasure`, written ν, is a Haar
  measure on the skew elements, and `skewUnit`, written δ, is a skew unit. For hermitian Γ, the
  element δΓ is skew (`New.Floors.Place.skewUnitMul`).
* `New.Floors.Place.flatChart`, `New.Floors.Place.quadricMeasure`: for hermitian `T`, an explicit
  chart of `h(x, x) = δ⁻¹ * b`, and the image of the flat measure under it. Here `h` is a hyperbolic
  plane plus `T` (`New.Floors.planeSumGram`).
* `New.Floors.Place.IsDisintegration`: disintegrations along `h(x, x)`. For hermitian `T`, the chart
  measures form a disintegration of the volume (`New.Floors.Place.isDisintegration_quadricMeasure`).
  Disintegrations are unique at every skew `b` (`New.Floors.Place.IsDisintegration.unique`). They
  move along a matrix `M` with `Mᴴ * J * M = T` that has a left inverse
  (`New.Floors.Place.IsDisintegration.map`).

Notation: for a ring with involution, `skewAdjoint A` is the group of elements with `star x = -x`,
and `x⁻¹ʳ` is the ring inverse, which is zero at non-units. The vector `x ⊕ᵥ y` on a disjoint union
of index sets is `x` on the first part and `y` on the second. The group `U T` consists of the
invertible matrices g with `gᴴ * T * g = T`.
-/

namespace New.Floors

instance (priority := 999) instTraceOneOfCharZero {A : Type*} [Field A] [CharZero A] [StarRing A] : TraceOne A where
  element := 2⁻¹
  element_add_star := by norm_num

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Units _root_.Function _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

variable {A}

/-! ### Skew elements -/

/-- The skew element x − x̄ attached to x. -/
abbrev skewPart (x : A) : skewAdjoint A := ⟨x - star x, by simp [skewAdjoint]⟩

/-- The product xβ of a hermitian element x and a skew element β, as a skew element. -/
abbrev hermitianMul (x : A) (hx : star x = x) (β : skewAdjoint A) : skewAdjoint A :=
  ⟨x * β, by simp [skewAdjoint, hx]⟩

section

variable [IsTopologicalRing A] [ContinuousStar A] [PolishSpace A]

/-- The skew elements form a closed subset of `A`, so they inherit a Polish and a locally compact
topology. -/
instance isClosed_skewAdjoint : IsClosed (skewAdjoint A : Set A) :=
  isClosed_eq continuous_star continuous_neg

instance instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions : PolishSpace (skewAdjoint A) := isClosed_skewAdjoint.polishSpace

instance instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions [LocallyCompactSpace A] : LocallyCompactSpace (skewAdjoint A) :=
  isClosed_skewAdjoint.locallyCompactSpace

end

variable [P : Place A] {ι : Type} [Fintype ι] [DecidableEq ι] (u : Aˣ) (T : Matrix ι ι A)
  (b : skewAdjoint A) (μ : Measure (ι → A)) {κ : Type*} [Fintype κ]

/-! ### Lemmas on measures, and the hyperbolic plane plus a form -/

/-- For a map f : Z → Z, a measure ζ on Z with ζ.map f = c⁻¹ • ζ, and c neither zero nor infinite,
the integral of g against ζ is c times the integral of g against the image ζ.map f. -/
lemma lintegral_eq_mul_lintegral_map {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {f : Z → Z}
    {c : ℝ≥0∞} {g : Z → ℝ≥0∞} (h_map : ζ.map f = c⁻¹ • ζ) (hc_ne_zero : c ≠ 0)
    (hc_ne_top : c ≠ ∞) : ∫⁻ x : Z, g x ∂ζ = c * ∫⁻ x : Z, g x ∂ζ.map f := by
  simp [h_map, ENNReal.mul_inv_cancel_left hc_ne_zero hc_ne_top]

/-- For a measure ζ on Z and f, g : Z → [0, ∞], if p holds ζ-almost everywhere and f = g where p
holds, then f and g have the same lower integral. -/
lemma lintegral_congr_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x = g x) :
    lintegral ζ f = lintegral ζ g := lintegral_congr_ae (hp.mono hfg)

/-- A continuous function f ≥ 0 of compact support has a finite integral against a measure ζ that
is finite on compact sets. -/
lemma lintegral_lt_top_of_hasCompactSupport {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {f : Z → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) : ∫⁻ y : Z, f y ∂ζ < ∞ := by
  have h_int : Integrable (fun y : Z ↦ (f y : ℝ)) ζ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hf_supp.comp_left NNReal.coe_zero)
  simp [lintegral_coe_eq_integral f h_int]

/-- Let F ≥ 0 be jointly continuous in x in X and y in Z, vanishing for y outside a compact set k,
and let ζ be finite on compact sets. Then x ↦ ∫ F(x, y) dζ(y) is continuous. -/
lemma continuous_lintegral_of_compact_support {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace Z] {ζ : Measure Z} [TopologicalSpace Z] [T2Space Z] [BorelSpace Z]
    [IsFiniteMeasureOnCompacts ζ] {k : Set Z} {F : X → Z → NNReal} (hk : IsCompact k)
    (hF : Continuous ↿F) (h_supp : ∀ (x : X) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous fun x : X ↦ ∫⁻ y : Z, F x y ∂ζ := by
  have h_zero (x : X) (y : Z) (hy : y ∉ k) : (F x y : ℝ) = 0 := by simpa using mt (h_supp x y) hy
  -- Each `F x` is integrable, so its lower integral is the Bochner integral.
  have h_eq (x : X) : ∫⁻ y, F x y ∂ζ = .ofReal (∫ y, F x y ∂ζ) :=
    lintegral_coe_eq_integral (F x) (HasCompactSupport.integrable (.intro hk (h_zero x)))
  simp only [h_eq]
  exact continuous_ofReal.comp <| continuousOn_univ.1 <|
    continuousOn_integral_of_compact_support hk (by fun_prop) fun x y _ ↦ h_zero x y

omit [MeasureSpace A] [Place A] in
/-- Let F ≥ 0 be jointly continuous in a skew element x of A and y in Z, vanishing for y outside
a compact set k, and let ζ be finite on compact sets. Then x ↦ ∫ F(x, y) dζ(y) is continuous and
finite. -/
lemma continuous_lintegral_and_lt_top {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [T2Space Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {k : Set Z}
    {F : skewAdjoint A → Z → NNReal} (hk : IsCompact k) (hF : Continuous ↿F)
    (h_supp : ∀ (x : skewAdjoint A) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous (fun x : skewAdjoint A ↦ ∫⁻ y : Z, F x y ∂ζ) ∧
    ∀ x : skewAdjoint A, ∫⁻ y : Z, F x y ∂ζ < ∞ :=
  ⟨continuous_lintegral_of_compact_support hk hF h_supp, fun x ↦
    lintegral_lt_top_of_hasCompactSupport (hF.uncurry_left x)
      (.of_support_subset_isCompact hk (h_supp x))⟩

section

omit [DecidableEq ι]

/-- For a place A and a finite index set ι, the map (s, t, w) ↦ (s, t) ⊕ w from A × A × A^ι to
vectors indexed by the disjoint union of Fin 2 and ι preserves the volume. -/
lemma measurePreserving_pair_sumElim :
    MeasurePreserving fun r : A × A × (ι → A) ↦ ![r.1, r.2.1] ⊕ᵥ r.2.2 := by
  have h_pair : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := A)).symm :=
    (volume_preserving_finTwoArrow A).symm
  exact (measurePreserving_sumElim.comp (h_pair.prod (.id _))).comp volume_preserving_prodAssoc.symm

end

/-- The Gram matrix of a hyperbolic plane plus the form T: block diagonal with blocks (0 1; 1 0)
and T. -/
abbrev planeSumGram : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) A := fromBlocks !![0, 1; 1, 0] 0 0 T

namespace Place

instance instSigmaFiniteSubtypeMemAddSubgroupSkewAdjointSkewMeasure : SigmaFinite P.skewMeasure := inferInstance

/-- The image of dt dw dν(a) under the flat chart `New.Floors.Place.flatChart`. For hermitian T it
is the fiber measure dv / dh(v, v) on the quadric h(v, v) = δ⁻¹b
(`isDisintegration_quadricMeasure`).

This makes Weil's fiber measures for a submersion explicit for the map v ↦ h(v, v), which is a
submersion at points whose coordinate t is a unit. -/
noncomputable abbrev quadricMeasure : Measure (Fin 2 ⊕ ι → A) :=
  (volume.prod skewMeasure).map (flatChart T b)

/-! ### Disintegrations along the form, and scaling of the volume -/

/-- The family l_b, indexed by skew b, disintegrates μ along h(x, x) = x̄ᵀJx. For continuous
compactly supported f ≥ 0, the integrals ∫ f dl_b are finite and continuous in b. Moreover, for
measurable f, we have ∫ f(h(x, x), x) dμ = ∬ f(δ⁻¹b, x) dl_b dν(b). -/
structure IsDisintegration (J : Matrix ι ι A) (l : skewAdjoint A → Measure (ι → A)) where
  /-- For continuous f ≥ 0 of compact support, b ↦ ∫ f d`l b` is continuous on the skew elements and
  finite. -/
  continuous_and_lt_top {f : (ι → A) → NNReal} : Continuous f → HasCompactSupport f →
      Continuous (∫⁻ x : ι → A, f x ∂l ·) ∧ ∀ b : skewAdjoint A, ∫⁻ x : ι → A, f x ∂l b < ∞
  /-- For measurable f, the integral of f(x̄ᵀJx, x) against μ is the integral over skew b, against
  ν, of the integral of f(δ⁻¹b, x) against `l b`. -/
  lintegral_eq (f : A × (ι → A) → ℝ≥0∞) : Measurable f →
      ∫⁻ x : ι → A, f (star x ⬝ᵥ J *ᵥ x, x) ∂μ =
        ∫⁻ b : skewAdjoint A, ∫⁻ x : ι → A, f (skewUnit⁻¹.1 * b, x) ∂l b ∂skewMeasure

lemma modulus_star (x : A) : P.modulus (star x) = P.modulus x := (modulus_star_and_neg x).left

/-- A matrix T over a place A whose determinant d satisfies d̄d = 1 preserves the volume of A^ι. -/
lemma measurePreserving_mulVec (T : Matrix ι ι A) (h_det_norm : star T.det * T.det = 1) :
    MeasurePreserving (T *ᵥ ·) := by
  have h_sq : P.modulus T.det ^ 2 = 1 ^ 2 := by
    simpa [modulus_star, sq] using congrArg P.modulus h_det_norm
  have h_md : P.modulus T.det = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective h_sq
  refine ⟨by fun_prop, ?_⟩
  simp [map_mulVec_volume ι T (.of_mul_eq_one_right _ h_det_norm), h_md]

variable {T b μ}

/-- Multiplication by a unit u maps the volume of A to (`modulus` u)⁻¹ times itself. -/
lemma map_mul_volume (u : Aˣ) : volume.map (u.val * ·) = (P.modulus u)⁻¹ • volume := by
  -- The case of a `1 × 1` matrix in `map_mulVec_volume`, carried along `(Fin 1 → A) ≃ A`.
  let e : (Fin 1 → A) ≃ᵐ A := MeasurableEquiv.funUnique (Fin 1) A
  have h_eval : MeasurePreserving e := volume_preserving_funUnique (Fin 1) A
  have h_det : MeasurePreserving (!![u.val] *ᵥ ·) volume ((P.modulus u)⁻¹ • volume) :=
    ⟨by fun_prop, by simpa using P.map_mulVec_volume (Fin 1) !![u.val] (by simp)⟩
  have h_conj : (u.val * ·) = e ∘ (!![u.val] *ᵥ ·) ∘ e.symm :=
    funext fun x ↦ by simp [e, dotProduct]
  rw [h_conj]
  exact ((h_eval.smul_measure _).comp (h_det.comp (h_eval.symm e))).map_eq

/-- For a place `A` (a locally compact star ring carrying a Haar measure ν = `skewMeasure` on its
skew elements and a modulus `modulus` describing how matrices scale volume), multiplication β ↦ uβ
by a hermitian unit `u` maps ν to (`modulus` u)^(-1/2) times ν. -/
lemma map_skewMeasure_hermitianMul (hu : star u.val = u) :
    skewMeasure.map (hermitianMul u.val hu) = P.modulus u ^ (-(1 / 2) : ℝ) • skewMeasure := by
  -- The chart `split` of `A` by two skew coordinates turns multiplication by `u` into `mul × mul`.
  -- So `mul × mul` scales `ν × ν` by `(modulus u)⁻¹`; evaluate on a square `S ×ˢ S`.
  let mul : skewAdjoint A → skewAdjoint A := hermitianMul u.val hu
  let split (p : skewAdjoint A × skewAdjoint A) : A := P.element * P.skewUnit⁻¹.val * p.1 + p.2
  have h_mul : Measurable mul := by fun_prop
  have h_split : MeasurePreserving split (skewMeasure.prod skewMeasure) := measurePreserving_split
  have h_fst (p : skewAdjoint A × skewAdjoint A) :
      P.skewUnit.val * (split p + star (split p)) = p.1 := by
    simp only [split, star_add, star_mul', star_skewUnit_inv, skewAdjoint.star_val_eq]
    linear_combination p.1.val * (Units.mul_inv P.skewUnit * (P.element + star P.element) +
      P.element_add_star)
  have h_inj : Injective split := fun a b hab ↦ by
    have h_eq : a.1 = b.1 := Subtype.ext (by rw [← h_fst, ← h_fst, hab])
    exact Prod.ext h_eq (by simpa [split, h_eq] using hab)
  have h_comm : split ∘ Prod.map mul mul = (u.val * ·) ∘ split :=
    funext fun p ↦ by simp [split, mul, mul_add, mul_left_comm]
  have h_prod : (skewMeasure.map mul).prod (skewMeasure.map mul) =
      (P.modulus u)⁻¹ • skewMeasure.prod skewMeasure := by
    refine (h_split.measurable.measurableEmbedding h_inj).map_injective ?_
    calc ((skewMeasure.map mul).prod (skewMeasure.map mul)).map split
        = (skewMeasure.prod skewMeasure).map (split ∘ Prod.map mul mul) := by
          rw [map_prod_map _ _ h_mul h_mul, Measure.map_map h_split.measurable (by fun_prop)]
      _ = volume.map (u.val * ·) := by
          rw [h_comm, ← Measure.map_map (by fun_prop) h_split.measurable, h_split.map_eq]
      _ = ((P.modulus u)⁻¹ • skewMeasure.prod skewMeasure).map split := by
          rw [map_mul_volume, (h_split.smul_measure _).map_eq]
  refine Measure.ext fun S _ ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc skewMeasure.map mul S ^ 2 = (P.modulus u)⁻¹ * skewMeasure S ^ 2 := by
        rw [sq, ← prod_prod, h_prod, Measure.smul_apply, prod_prod, _root_.smul_eq_mul, sq]
    _ = (P.modulus u ^ (-(1 / 2) : ℝ) • skewMeasure) S ^ 2 := by
        simp [mul_pow, ← rpow_mul_natCast, rpow_neg_one]

/-- For a hermitian unit u, the map β ↦ skew part of τuβ (τ the trace-one element of the place, skew
part of x being x − x̄), which equals β ↦ uβ, maps the measure ν on the skew elements to (`modulus`
u)^(-1/2) times ν. -/
lemma map_skewMeasure_mul_unit (hu : star u.val = u) :
    skewMeasure.map (fun β : skewAdjoint A ↦ skewPart (P.element * u * β.val)) =
      (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • skewMeasure := by
  have h_skewPart (β : skewAdjoint A) :
      skewPart (P.element * u * β.val) = hermitianMul u.val hu β := by
    refine Subtype.ext ?_
    calc P.element * u * β.val - star (P.element * u * β.val) = (P.element + star P.element) *
           (u * β.val) := by
          rw [star_mul', star_mul', hu, skewAdjoint.star_val_eq]
          ring
      _ = u * β.val := by rw [element_add_star, one_mul]
  rw [funext h_skewPart, map_skewMeasure_hermitianMul u hu, rpow_neg, one_div]

/-! ### Properties of the chart and of disintegrations -/

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] (u : Aˣ) {T : Matrix ι ι A} {b : skewAdjoint A}
  {μ : Measure (ι → A)} {κ : Type} [Fintype κ]

/-- For a place `A` with skew unit δ (`skewUnit`) and trace-one element τ, let `T` be a hermitian
ι×ι matrix, `b` a skew-adjoint element, and h the hermitian form whose Gram matrix `planeSumGram T`
is a hyperbolic plane (e, e') plus `T`. For p = ((t, w), a) with t a unit, w : ι → A and a
skew-adjoint, the flat-chart point x = (t̄⁻¹τ(δ⁻¹b − h(w, w)) + ta)e + te' + w (`flatChart T b p`)
satisfies h(x, x) = star x ⬝ᵥ `planeSumGram T` *ᵥ x = δ⁻¹b, that is, x lies on the quadric of b. -/
lemma form_flatChart (hT : Tᴴ = T) {p : (A × (ι → A)) × skewAdjoint A} (hp : IsUnit p.1.1) :
    star (flatChart T b p) ⬝ᵥ planeSumGram T *ᵥ flatChart T b p = skewUnit⁻¹.val * b := by
  obtain ⟨⟨t, w⟩, a⟩ := p
  let q : A := star w ⬝ᵥ T *ᵥ w
  -- The skew term `t a t̄` cancels against its conjugate, and `τ + star τ = 1`.
  suffices ((star t)⁻¹ʳ * P.element * (skewUnit⁻¹.val * b - q) + t * a) * star t +
      t * (t⁻¹ʳ * star P.element * (skewUnit⁻¹.val * b - q) - star t * a) + q = skewUnit⁻¹.val * b
        by
    simpa [flatChart, fromBlocks_mulVec, star_sumElim, inverse_star,
      star_dotProduct_mulVec_comm hT w w,
      ← sub_eq_add_neg]
  linear_combination (skewUnit⁻¹.val * b - q) * (P.element * inverse_mul_cancel (star t) hp.star +
    star P.element * inverse_mul_cancel t hp + P.element_add_star)

/-- Let ν be the Haar measure on the skew elements, δ the skew unit and τ the element of trace one.
Let S be a set of skew elements and u a unit. Suppose that for any two pairs p, q in S × S, with
(β, β') = p − q, the element u(τδ⁻¹β + β') lies in C. If vol(C) / `modulus` u ≤ x², then
ν(S) ≤ x. -/
lemma skewMeasure_le_of_sub_mem {S : Set (skewAdjoint A)} {C : Set A} {x : ℝ≥0∞}
    (h_sub : ∀ p ∈ S ×ˢ S, ∀ q ∈ S ×ˢ S,
      u * (P.element * skewUnit⁻¹.val * ((p - q).1 : A) + ((p - q).2 : A)) ∈ C)
    (h_vol : (P.modulus u)⁻¹ * volume C ≤ x ^ 2) : skewMeasure S ≤ x := by
  -- A translate of `S ×ˢ S` lies in the preimage of `C` under `F`, the chart of
  -- `measurePreserving_split` followed by multiplication by `u`.
  let F (p : skewAdjoint A × skewAdjoint A) : A := u.val * (P.element * skewUnit⁻¹.val * p.1 + p.2)
  have hF : MeasurePreserving F (skewMeasure.prod skewMeasure) ((P.modulus u)⁻¹ • volume) :=
    .comp ⟨by fun_prop, map_mul_volume u⟩ measurePreserving_split
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, sq, ← prod_prod]
  calc skewMeasure.prod skewMeasure (S ×ˢ S) ≤ skewMeasure.prod skewMeasure (F ⁻¹' C) :=
        measure_le_of_sub_mem fun p hp ↦ ⟨p, fun q hq ↦ h_sub q hq p hp⟩
    _ ≤ x ^ 2 := (hF.measure_preimage_le C).trans h_vol

/-- The measures of a disintegration along the form with matrix T are finite on compact sets. -/
lemma IsDisintegration.isFiniteMeasureOnCompacts {l : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (b : skewAdjoint A) : IsFiniteMeasureOnCompacts (l b) := by
  refine ⟨fun K hK ↦ ?_⟩
  -- A continuous `f ≥ 0` of compact support that is one on `K` bounds the measure of `K`.
  obtain ⟨f, hf_one, -, hf_supp, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  calc l b K ≤ ∫⁻ x, (f x).toNNReal ∂l b :=
        meas_le_lintegral₀ (by fun_prop) fun x hx ↦ by simp [hf_one hx]
    _ < ∞ := (hl.continuous_and_lt_top (by fun_prop) (hf_supp.comp_left Real.toNNReal_zero)).right b

/-- Two disintegrations l, l' of the same measure μ along the form h(x, x) = x̄ᵀTx agree at every
skew element b. Here `IsDisintegration` requires two things: that ∫ f dl_b be finite and continuous
in b for continuous compactly supported f ≥ 0, and that ∫ f(h(x, x), x) dμ = ∬ f(δ⁻¹b, x) dl_b dν(b)
for measurable f. The continuity in b is why equality holds at every b rather than only almost
everywhere. -/
lemma IsDisintegration.unique {l l' : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (hl' : IsDisintegration μ T l') : l b = l' b := by
  classical
  -- Test against `f ≥ 0` continuous of compact support. The functions `b ↦ ∫⁻ f ∂l b` and
  -- `b ↦ ∫⁻ f ∂l' b` are continuous and have the same integral over every measurable set.
  have h_fin : IsFiniteMeasureOnCompacts (l b) := hl.isFiniteMeasureOnCompacts b
  have h_fin' : IsFiniteMeasureOnCompacts (l' b) := hl'.isFiniteMeasureOnCompacts b
  refine ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  obtain ⟨h_cont, -⟩ := hl.continuous_and_lt_top f.continuous f.hasCompactSupport
  obtain ⟨h_cont', -⟩ := hl'.continuous_and_lt_top f.continuous f.hasCompactSupport
  have h_setLIntegral : ∀ S : Set (skewAdjoint A), MeasurableSet S → skewMeasure S < ∞ →
      ∫⁻ β in S, ∫⁻ x, f x ∂l β ∂skewMeasure = ∫⁻ β in S, ∫⁻ x, f x ∂l' β ∂skewMeasure := by
    rintro _ ⟨s, hs, rfl⟩ -
    -- Both sides equal `∫⁻ x, Φ (h(x, x), x) ∂μ`.
    let Φ (p : A × (ι → A)) : ℝ≥0∞ := f p.2 * s.indicator 1 (skewUnit.1 * p.1)
    have hΦ : Measurable Φ := by fun_prop (disch := assumption)
    have h_both : ∫⁻ β : skewAdjoint A, (∫⁻ x, f x ∂l β) * s.indicator 1 β.val ∂skewMeasure =
        ∫⁻ β : skewAdjoint A, (∫⁻ x, f x ∂l' β) * s.indicator 1 β.val ∂skewMeasure := by
      simpa (disch := fun_prop) [Φ, lintegral_mul_const] using
        (hl.lintegral_eq Φ hΦ).symm.trans (hl'.lintegral_eq Φ hΦ)
    simpa [indicator, ← lintegral_indicator (measurable_subtype_coe hs)] using h_both
  have h_eq : (∫⁻ x, f x ∂l ·) = (∫⁻ x, f x ∂l' ·) :=
    eq_of_ae_eq (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h_cont.measurable
      h_cont'.measurable h_setLIntegral) h_cont h_cont'
  have h_toReal (m : Measure (ι → A)) : ∫ x, (f x : ℝ) ∂m = (∫⁻ x, f x ∂m).toReal :=
    (f.toBoundedContinuousFunction.toReal_lintegral_coe_eq_integral m).symm
  rw [h_toReal, h_toReal, congrFun h_eq b]

/-- Let l disintegrate μ along the form with matrix T: measurable f satisfy ∫ f(x̄ᵀTx, x) dμ = ∬
f(δ⁻¹b, x) dl_b dν(b), and ∫ f dl_b is finite and continuous in b for continuous compactly
supported f ≥ 0. If M has a left inverse L and pulls the form J back to T, then the images of l_b
under M disintegrate the image of μ along J. -/
lemma IsDisintegration.map [DecidableEq ι] {l : skewAdjoint A → Measure (ι → A)} {M : Matrix κ ι A}
    {J : Matrix κ κ A} {L : Matrix ι κ A} (hl : IsDisintegration μ T l) (hJ : Mᴴ * J * M = T)
    (hL : L * M = 1) :
    IsDisintegration (μ.map (M *ᵥ ·)) J fun b : skewAdjoint A ↦ (l b).map (M *ᵥ ·) := by
  -- `M *ᵥ ·` has the continuous left inverse `L *ᵥ ·`, so it is a closed embedding.
  have h_emb : Topology.IsClosedEmbedding (M *ᵥ ·) :=
    LeftInverse.isClosedEmbedding (f := (L *ᵥ ·)) (fun x ↦ by simp [hL]) (by fun_prop) (by fun_prop)
  have h_form (x : ι → A) : star (M *ᵥ x) ⬝ᵥ J *ᵥ M *ᵥ x = star x ⬝ᵥ T *ᵥ x := by
    simp [star_mulVec_dotProduct, ← Matrix.mul_assoc, hJ]
  refine ⟨fun {f} hf hf_supp ↦ ?_, fun f hf ↦ ?_⟩ <;>
    simp only [h_emb.measurableEmbedding.lintegral_map, h_form]
  · exact hl.continuous_and_lt_top (by fun_prop) (hf_supp.comp_isClosedEmbedding h_emb)
  · exact hl.lintegral_eq (f ∘ Prod.map id (M *ᵥ ·)) (by fun_prop)

/-- Let `T` be any square matrix over `A` (not assumed hermitian), ν the Haar measure `skewMeasure`
on the skew elements, and `K` a compact subset of `Fin 2 ⊕ ι → A`. Let h be the form with Gram
matrix `planeSumGram T` (a hyperbolic plane e, e' plus T), and consider the flat chart
`flatChart T b` ((t, w), a) ↦ (t̄⁻¹τ(δ⁻¹b − h(w, w)) + ta)e + te' + w, where t̄⁻¹ is zero if t̄ is
not a unit. Then the supremum over skew `b` of the ν-measure of the fibre {a | flatChart T b ((t,
w), a) ∈ K} has finite lower integral over (t, w) ∈ A × (ι → A). -/
lemma lintegral_iSup_fibre_lt_top {K : Set (Fin 2 ⊕ ι → A)} (hK : IsCompact K) :
    ∫⁻ p : A × (ι → A), ⨆ b : skewAdjoint A,
      skewMeasure {a : skewAdjoint A | flatChart T b (p, a) ∈ K} < ∞ := by
  -- For a unit `t`, the fibre over `p = (t, w)` has measure `≤ ‖g t * √N‖` by
  -- `skewMeasure_le_of_sub_mem`, uniformly in `b`, and it is empty unless `p` lies in the
  -- compact `K₁ ×ˢ K₂`.
  obtain ⟨g, hg_int, hg⟩ : ∃ g : A → ℝ, LocallyIntegrable g volume ∧
      ∀ u : Aˣ, (P.modulus u)⁻¹ ≤ ‖g u‖ₑ ^ 2 := P.exists_locallyIntegrable_bound
  -- `C` holds the values `t (τ skewUnit⁻¹ β + β')` for differences `β`, `β'` of points of a fibre.
  let C : Set A :=
    (fun ((x₁, x₂), (y₁, y₂)) ↦ P.element * skewUnit⁻¹.val * (x₁ (inl 0) - y₁ (inl 0)) +
      (x₂ (inl 0) - y₂ (inl 0))) '' (K ×ˢ K) ×ˢ K ×ˢ K
  have hC : IsCompact C := ((hK.prod hK).prod (hK.prod hK)).image_of_continuous _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, volume C < N := ENNReal.exists_nat_gt hC.measure_ne_top
  let K₁ : Set A := (· (inl 1)) '' K
  let K₂ : Set (ι → A) := (· ∘ inr) '' K
  have h_int : IntegrableOn (fun p : A × (ι → A) ↦ g p.1 * √N) (K₁ ×ˢ K₂) :=
    ((hg_int.integrableOn_isCompact (hK.image_of_continuous _)).mul_prod
      (integrableOn_const (hK.image_of_continuous _).measure_ne_top)).mono_measure
        (prod_restrict K₁ K₂).ge
  suffices h_bound : ∀ᵐ p : A × (ι → A), ⨆ b, skewMeasure {a | flatChart T b (p, a) ∈ K} ≤
      (K₁ ×ˢ K₂).indicator (fun p ↦ ‖g p.1 * √N‖ₑ) p from
    calc _ ≤ ∫⁻ p in K₁ ×ˢ K₂, ‖g p.1 * √N‖ₑ :=
          (lintegral_mono_ae h_bound).trans (lintegral_indicator_le _ _)
      _ < ∞ := h_int.hasFiniteIntegral
  filter_upwards [quasiMeasurePreserving_fst.ae ae_isUnit] with p hp
  refine iSup_le fun b ↦ ?_
  let x (a : skewAdjoint A) : Fin 2 ⊕ ι → A := flatChart T b (p, a)
  by_cases hpK : p ∈ K₁ ×ˢ K₂
  · have h_vol : (P.modulus hp.unit)⁻¹ * volume C ≤ ‖g p.1 * √N‖ₑ ^ 2 := by
      simpa [mul_pow, ← enorm_pow] using mul_le_mul' (hg hp.unit) hN.le
    rw [indicator_of_mem hpK]
    refine skewMeasure_le_of_sub_mem hp.unit (fun a ha a' ha' ↦ ?_) h_vol
    -- The first coordinate of the chart point is affine in `a`, with slope `p.1`.
    refine ⟨((x a.1, x a.2), (x a'.1, x a'.2)), ⟨ha, ha'⟩, ?_⟩
    simp [x, flatChart, mul_sub, mul_add, mul_left_comm]
  · have h_empty : {a | x a ∈ K} = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha ↦ hpK ⟨⟨x a, ha, ?_⟩, ⟨x a, ha, ?_⟩⟩ <;>
        simp [x, flatChart]
    simp [x, h_empty]

/-- Let T be hermitian, t a unit, w a vector and h the form of `planeSumGram T`. The integral over
s of f(h(x, x), x) at x = (s, t, w) is the double integral over skew b, a of f(δ⁻¹b, x) at the
chart point x of ((t, w), a) on the quadric of b. -/
lemma lintegral_form_eq_lintegral_flatChart (hT : Tᴴ = T)
    {f : A × (Fin 2 ⊕ ι → A) → ℝ≥0∞} (hf : Measurable f) (t : Aˣ) (w : ι → A) :
    ∫⁻ s : A, f (star (![s, t.val] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t.val] ⊕ᵥ w),
        ![s, t.val] ⊕ᵥ w) =
      ∫⁻ b : skewAdjoint A, ∫⁻ a : skewAdjoint A,
        f (skewUnit⁻¹.val * b, flatChart T b ((t.val, w), a)) ∂skewMeasure ∂skewMeasure := by
  -- Substitute `s b a = (star t)⁻¹ * (τ δ⁻¹ b + a - shift)`, with `shift = τ h(w, w)`, and scale
  -- `a` by `t t̄`; then `(s, t, w)` is the chart point.
  let G (s : A) : ℝ≥0∞ :=
    f (star (![s, t.val] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t.val] ⊕ᵥ w), ![s, t.val] ⊕ᵥ w)
  let starInv : Aˣ := star t⁻¹
  let shift : A := P.element * star w ⬝ᵥ T *ᵥ w
  let s (b a : skewAdjoint A) : A := starInv * (P.element * skewUnit⁻¹.1 * b + a - shift)
  let scale (a : skewAdjoint A) : skewAdjoint A := hermitianMul ↑(t * star t) (star_mul_star ..) a
  have h_point (b a : skewAdjoint A) : ![s b (scale a), t] ⊕ᵥ w = flatChart T b ((t, w), a) := by
    have h_coord : s b (scale a) =
        (star t.val)⁻¹ʳ * P.element * (skewUnit⁻¹.val * b - star w ⬝ᵥ T *ᵥ w) + t * a := by
      simp only [s, starInv, shift, scale, ← coe_star, inverse_unit, star_inv, val_mul]
      linear_combination t * a * Units.inv_mul (star t)
    rw [h_coord, flatChart]
  have h_scale : skewMeasure.map scale = (P.modulus ↑(t * star t) ^ (2⁻¹ : ℝ))⁻¹ • skewMeasure := by
    rw [map_skewMeasure_hermitianMul, rpow_neg, one_div]
  -- The Jacobian of the substitution is `modulus (star t)⁻¹ * modulus (t t̄) ^ (1 / 2) = 1`.
  have h_jac : P.modulus starInv * P.modulus (t * star t).1 ^ (2⁻¹ : ℝ) = 1 := by
    simp [starInv, ← sq, ← rpow_natCast_mul, ENNReal.inv_mul_cancel]
  calc ∫⁻ y, G y = P.modulus starInv * ∫⁻ y, G (starInv * (y - shift)) := by
        rw [lintegral_eq_mul_lintegral_map (map_mul_volume starInv) (by simp) (by simp),
          lintegral_map (by fun_prop) (by fun_prop), ← lintegral_sub_right_eq_self _ shift]
    _ = P.modulus starInv * ∫⁻ a, ∫⁻ b, G (s b a) ∂skewMeasure ∂skewMeasure := by
      rw [← measurePreserving_split.lintegral_comp (by fun_prop),
        lintegral_prod_symm _ (by fun_prop)]
    _ = ∫⁻ a, ∫⁻ b, G (s b (scale a)) ∂skewMeasure ∂skewMeasure := by
      rw [lintegral_eq_mul_lintegral_map h_scale (by simp) (by simp [mul_eq_top]), ← mul_assoc,
        h_jac, one_mul, lintegral_map (by fun_prop) (by fun_prop)]
    _ = ∫⁻ b, ∫⁻ a, G (s b (scale a)) ∂skewMeasure ∂skewMeasure :=
      lintegral_lintegral_swap (by fun_prop)
    _ = _ := by simp only [G, h_point, form_flatChart hT, t.isUnit]

/-- For T hermitian, f ≥ 0 continuous of compact support and a base point p = (t, w) with t a
unit, the integral of f over the fibre of the flat chart at p is continuous in b. -/
lemma continuous_lintegral_flatChart (hT : Tᴴ = T) {f : (Fin 2 ⊕ ι → A) → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) {p : A × (ι → A)} (hp : IsUnit p.1) :
    Continuous fun b : skewAdjoint A ↦
      ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure := by
  -- The coordinate `a` is recovered from the chart point by `π`, free of `b`, so it stays in
  -- the compact set `π '' tsupport f`.
  let π (x : Fin 2 ⊕ ι → A) : skewAdjoint A := skewPart (star P.element * p.1⁻¹ʳ * x (inl 0))
  have hπ (b a : skewAdjoint A) : π (flatChart T b (p, a)) = a := by
    let q : A := star p.2 ⬝ᵥ T *ᵥ p.2
    have h_inv : p.1⁻¹ʳ * p.1 = 1 := inverse_mul_cancel p.1 hp
    -- With `s` the first coordinate, expand `τ̄ t⁻¹ s - τ t̄⁻¹ s̄`: the hermitian terms cancel, and
    -- `(τ̄ + τ) a = a` remains.
    suffices star P.element * p.1⁻¹ʳ * (star p.1⁻¹ʳ * element * (skewUnit⁻¹.val * b - q) + p.1 * a)
      -
        P.element * star p.1⁻¹ʳ * (p.1⁻¹ʳ * star P.element * (skewUnit⁻¹.val * b - q) - star p.1 *
          a) = a by
      simpa [Subtype.ext_iff, π, flatChart, inverse_star, star_dotProduct_mulVec_comm hT p.2 p.2,
        ← sub_eq_add_neg]
    have h_inv_star : star p.1⁻¹ʳ * star p.1 = 1 := by rw [← star_mul', h_inv, star_one]
    linear_combination a.val * (star P.element * h_inv + P.element * h_inv_star +
      P.element_add_star)
  have h_chart : Continuous fun q : skewAdjoint A × skewAdjoint A ↦ flatChart T q.1 (p, q.2) := by
    simp only [flatChart, continuous_pi_iff, Sum.forall, elim_inl, elim_inr]
    exact ⟨by fun_prop, by fun_prop⟩
  exact continuous_lintegral_of_compact_support (hf_supp.image_of_continuous π) (hf.comp h_chart)
    fun b a h_ne ↦ ⟨flatChart T b (p, a), subset_closure h_ne, hπ b a⟩

/-- For f ≥ 0 continuous of compact support, the integral of f over the fibre of the flat chart at
p = (t, w) is at most sup f times the supremum over b of the ν-measures of the sets
{a | the chart point at (p, a) for b lies in the topological support of f}. -/
lemma lintegral_flatChart_le {f : (Fin 2 ⊕ ι → A) → NNReal} (hf : Continuous f)
    (hf_supp : HasCompactSupport f) (b : skewAdjoint A) (p : A × (ι → A)) :
    ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure ≤ ofNNReal (iSup f) *
      ⨆ β : skewAdjoint A, skewMeasure {a : skewAdjoint A | flatChart T β (p, a) ∈ tsupport f} := by
  let S (β : skewAdjoint A) : Set (skewAdjoint A) := {a | flatChart T β (p, a) ∈ tsupport f}
  calc _ = ∫⁻ a in S b, f (flatChart T b (p, a)) ∂skewMeasure := Eq.symm <|
        setLIntegral_eq_of_support_subset fun a ha ↦ subset_closure (by simpa using ha)
    _ ≤ ∫⁻ _ in S b, ofNNReal (iSup f) ∂skewMeasure :=
        lintegral_mono fun a ↦ coe_le_coe.2 (le_ciSup (hf_supp.isCompact_range hf).bddAbove _)
    _ ≤ ofNNReal (iSup f) * ⨆ β, skewMeasure (S β) := by
        grw [setLIntegral_const, ← le_iSup _ b]

/-- Let `T` be hermitian and let h be the form with Gram matrix `planeSumGram T` (a hyperbolic plane
plus T). The measures `quadricMeasure T b` are the images of dt dw dν(a) under the flat chart. They
disintegrate `volume` along h(v, v): they are the fibre measures on h(v, v) = δ⁻¹b for skew b, with
base measure ν. -/
lemma isDisintegration_quadricMeasure (hT : Tᴴ = T) :
    IsDisintegration volume (planeSumGram T) (quadricMeasure T) := by
  -- Both properties are checked in the coordinates `((t, w), a)` of the chart, where `t` may be
  -- taken to be a unit.
  have h_unit : ∀ᵐ p : A × (ι → A), IsUnit p.1 := quasiMeasurePreserving_fst.ae ae_isUnit
  refine ⟨fun {f} hf hf_supp ↦ ?_, fun f hf ↦ ?_⟩ <;>
    simp (disch := fun_prop) only [quadricMeasure, lintegral_map, lintegral_prod]
  · -- Finiteness and continuity in `b`: the integrals over the fibres have a majorant free of `b`.
    let bound (p : A × (ι → A)) : ℝ≥0∞ := ofNNReal (iSup f) *
      ⨆ β : skewAdjoint A, skewMeasure {a | flatChart T β (p, a) ∈ tsupport f}
    have h_fin : ∫⁻ p, bound p < ∞ := by
      simpa [bound, lintegral_const_mul'] using
        mul_lt_top coe_lt_top (lintegral_iSup_fibre_lt_top hf_supp)
    refine ⟨continuous_iff_continuousAt.2 fun b ↦ ?_,
      fun b ↦ (lintegral_mono (lintegral_flatChart_le hf hf_supp b)).trans_lt h_fin⟩
    have h_cont_fibre : ∀ᵐ p : A × (ι → A),
        ContinuousAt (fun β : skewAdjoint A ↦ ∫⁻ a, f (flatChart T β (p, a)) ∂skewMeasure) b :=
      h_unit.mono fun p hp ↦ (continuous_lintegral_flatChart hT hf hf_supp hp).continuousAt
    exact tendsto_lintegral_filter_of_dominated_convergence bound (.of_forall (by fun_prop))
      (.of_forall fun β ↦ .of_forall (lintegral_flatChart_le hf hf_supp β)) h_fin.ne h_cont_fibre
  · -- The disintegration formula, in coordinates `x = (s, t, w)`, for fixed `w` and unit `t`.
    let Φ (x : Fin 2 ⊕ ι → A) : ℝ≥0∞ := f (star x ⬝ᵥ planeSumGram T *ᵥ x, x)
    let fibre (b : skewAdjoint A) (p : A × (ι → A)) : ℝ≥0∞ :=
      ∫⁻ a, f (skewUnit⁻¹.val * b, flatChart T b (p, a)) ∂skewMeasure
    calc ∫⁻ x, Φ x = ∫⁻ r : A × A × (ι → A), Φ (![r.1, r.2.1] ⊕ᵥ r.2.2) :=
          (measurePreserving_pair_sumElim.lintegral_comp (by fun_prop)).symm
      _ = ∫⁻ p : A × (ι → A), ∫⁻ s : A, Φ (![s, p.1] ⊕ᵥ p.2) := lintegral_prod_symm' _ (by fun_prop)
      _ = ∫⁻ p, ∫⁻ b, fibre b p ∂skewMeasure := lintegral_congr_of_ae_imp h_unit fun p hp ↦
          lintegral_form_eq_lintegral_flatChart hT hf hp.unit p.2
      _ = ∫⁻ b, ∫⁻ p, fibre b p ∂volume ∂skewMeasure := lintegral_lintegral_swap (by fun_prop)

end Place

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.QuadricBlocks
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Solving the equation of a quadric in a block of coordinates

Let a hermitian form T on A^κ be the orthogonal sum of an orthonormal block and of its complement.
On a quadric in a hyperbolic plane plus T the part w of a vector outside the block is free, and the
part in the block lies on a quadric of the block, whose value is that of the given quadric minus
h(w, w). The measure of the quadric is the volume in w times the measures of these quadrics of the
block. This holds at any place, for any s-finite kernel that disintegrates the volume of the block
along its form.

## Main definitions and results
* `New.Floors.Place.IsSolvedIn`: a measure is the volume in the coordinates outside a block times
  an s-finite kernel of measures in the coordinates of the block, each of mass at most M on a box.
* `New.Floors.Place.IsDisintegration.lintegral_lintegral_comm`: on the orthogonal sum of two
  spaces, each with an s-finite kernel that disintegrates its measure, the equation of a quadric
  may be solved in either of them.
* `New.Floors.Place.IsDisintegration.isSolvedIn_quadricMeasure`: the measure of a quadric is solved
  in an orthonormal block, given an s-finite kernel on the quadrics of the block that disintegrates
  the volume and gives mass at most M to a box.

Notions from other files:
* `New.Floors.Place`: a star ring A with Haar volume, an element τ of trace one, a skew unit δ and
  a Haar measure ν on the skew elements.
* `New.Floors.Place.quadricMeasure`: the measure on the quadric h(y, y) = δ⁻¹ b in a hyperbolic
  plane plus T, the image of a product measure under `New.Floors.Place.flatChart`. Here b, the
  index of the quadric, is skew.
* `New.Floors.Place.IsDisintegration`: a family of measures on the quadrics of a form, continuous
  in the index, whose integral over the index is a given measure.

## Relation to the literature
Elementary: Tonelli's theorem and the invariance of Haar measure.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Sum _root_.Set.Sum _root_.Function _root_.GRHReadable.New.Floors.FloorGroups

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {B κ : Type} [Fintype B] [Fintype κ] {S : Set A} {M : ℝ≥0∞}

/-- The vectors with all coordinates in S. -/
abbrev coordinateBox (κ : Type) (S : Set A) : Set (κ → A) := {x : κ → A | ∀ i : κ, x i ∈ S}

/-- The images of an s-finite measure under a measurable family of maps form an s-finite kernel. -/
lemma exists_kernel_eq_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ] {K : X × Z → Y} (hK : Measurable K) :
    ∃ l : Kernel X Y, IsSFiniteKernel l ∧ ∀ x : X, l x = ζ.map fun z : Z ↦ K (x, z) := by
  refine ⟨(Kernel.id ×ₖ Kernel.const X ζ).map K, inferInstance, fun x ↦ ?_⟩
  rw [Kernel.map_apply _ hK, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, dirac_prod,
    Measure.map_map hK measurable_prodMk_left]
  rfl

namespace Place

/-- The index of the quadric h(x, x) = r: the skew element τδr − star (τδr), with τ of trace one and
δ the skew unit of the place. It is δr if r is hermitian. -/
def quadricIndex (r : A) : skewAdjoint A := skewPart (P.element * P.skewUnit * r)

/-- The index of the quadric h(x, x) = r is a measurable function of r. -/
@[fun_prop]
lemma measurable_quadricIndex : Measurable (quadricIndex : A → skewAdjoint A) := by
  unfold quadricIndex
  fun_prop

end Place

end New.Floors
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.TotalMass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measure on U(J): U(n) has mass one, covering bounds for norm balls

The measure `volume` on `U J` is the compact dual measure `New.haarU J`, normalised by
`New.volU n = ∏ i < n, 2 π ^ (i + 1) / i!`, the product of the areas of the unit spheres of
`ℂ, …, ℂ ^ n`. The first part shows that U(n) has mass one, by computing the image of Lebesgue
measure under the Gram map in two ways. For the second part let `J` be a hermitian involution of
size `n`, `j : S →* U J` a proper homomorphism, and `ν` a right invariant measure on `S` that is
finite on compact sets. Then norm balls are compared by a covering argument, with operator norms
throughout.

## Main definitions and results

* `New.exists_hasGramDensity`: near the identity, the image of Lebesgue measure under the
  Gram map `Y ↦ Yᴴ Y` of square matrices is `volU n / 2 ^ n` times Lebesgue measure. One column
  ranges over a sphere, and the parts of the other columns orthogonal to it form a square matrix of
  size `n - 1`.
* `New.isProbabilityMeasure_haarU`: for `J = 1` the measure has mass one, by comparison with the
  polar formula `New.IsGramSection.lintegral_eq`. The same holds for the sign matrix with all signs
  equal to 1.
* `New.DiscreteSeries.measure_ball_le_covering`: for `D, R ≥ 1` the set `‖j s * y‖ ≤ R` has at most
  `(3 D R²) ^ (2 n²)` times the measure of the ball `‖j s - 1‖ ≤ 1 / D`.
* `New.DiscreteSeries.integral_decay_le`, `New.DiscreteSeries.lintegral_decay_le`: for `n ≥ 1` and a
  natural number `c > 8 n²` the function `(2 / ‖j s * y‖) ^ c` is integrable, with integral at most
  `16 ^ c` times the measure of `‖j s - 1‖ ≤ 1`.

Notions from other files:
* `New.gramCoords J Y`: the real coordinates `skewCoords (I • (Yᴴ J Y))` of the hermitian matrix
  `Yᴴ J Y`: with `x = I • (Yᴴ J Y)` they are `(x a b).re + (x a b).im`, divided by `√2` for `a ≠ b`.
* `New.U J`: the group of matrices `g` with `gᴴ J g = J`; thus `U 1` is the unitary group.
* `New.sphereDensity k r`: the number `2 π ^ k r ^ (k - 1) / (k - 1)!`.

## Relation to the literature

Known result: volume of U(n), polynomial volume growth of U(J).
Here J is any hermitian matrix with J² = 1, and the measure is normalised so that U(n) has mass one.
The covering bound for norm balls holds for any group with a right invariant measure and a
homomorphism to U(J), with an explicit crude constant. Source: L. K. Hua, Harmonic Analysis of
Functions of Several Complex Variables in the Classical Domains (1963), ch. III; I. G. Macdonald,
The volume of a compact Lie group, Invent. Math. 56 (1980); B. Gross, On the motive of a reductive
group, Invent. Math. 130 (1997).
-/

/-! ## U(n) has mass one -/

/-!
## Covering bounds for norm balls in U(J) and integrals of (2/‖j s y‖)^c

The covering bound compares volumes of balls in the real space of matrices, of dimension `2 n²`. The
integral bound integrates it over the level sets of the norm.
-/

section HaarCovering

open _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]
  {S : Type} [Group S] [MeasurableSpace S]

/-- The sublevel set `{s | f s ≤ r}` of a continuous function `f` has nonzero measure when
`f 1 < r`, for a measure `ν` that is positive on nonempty open sets. -/
lemma New.measure_sublevel_ne_zero (ν : Measure S) [TopologicalSpace S] [ν.IsOpenPosMeasure]
    {f : S → ℝ} {r : ℝ} (h_one : f 1 < r := by simp) (hf : Continuous f := by fun_prop) :
    ν {s : S | f s ≤ r} ≠ 0 :=
  (ν.measure_pos_of_mem_nhds (hf.tendsto 1 (ge_mem_nhds h_one))).ne'

namespace New.DiscreteSeries

/-- The bound of `integral_decay_le` for the lower Lebesgue integral: for a proper `j : S →* U J`,
`ν` right invariant and finite on compact sets, `n ≥ 1` and `c > 8 n²`, the integral of
`(2 / ‖j s * y‖) ^ c` is at most `16 ^ c` times the measure of the set where `‖j s - 1‖ ≤ 1`. -/
theorem lintegral_decay_le (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν] [BorelSpace S] [Nonempty n]
    (hj : IsProperMap j) {c : ℕ} (hc : 8 * card n ^ 2 < c) (y : U J) :
    ∫⁻ s : S, ENNReal.ofReal ((2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ∂ν ≤
      ENNReal.ofReal (16 ^ c) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
  obtain ⟨h_int, h_le⟩ := integral_decay_le ν hj hc y
  calc _ = ENNReal.ofReal (∫ s : S, (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun s ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1}) :=
        ENNReal.ofReal_le_ofReal h_le
    _ = ENNReal.ofReal (16 ^ c) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_measureReal (measure_ball_ne_top_of_isProperMap ν hj 1)]

end New.DiscreteSeries

end HaarCovering
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-- O is a discrete valuation ring of characteristic 0, finite and free over ℤ_ℓ, with finite
quotients by nonzero ideals: the integer ring of a finite extension of ℚ_ℓ. -/
class PadicIntegerRing (O : Type*) (ℓ : outParam ℕ) [Fact ℓ.Prime]
    [CommRing O] extends Algebra ℤ_[ℓ] O, DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O,
  Ring.HasFiniteQuotients O

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

/-- The submodule of the functions `c : Γ → Bⁿ` killed by every relation `f` in `R`, that is, with
`∑ γ, f γ • c γ = 0` in `Bⁿ`. -/
def obeying : Submodule O (Γ → n → B) := ⨅ f ∈ R, (relEval B f).ker

variable {R B S T Z}

lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0 := by simp [obeying]

/-- The set of matrix-valued relations, one for each pair (g, h), expressing the cocycle
identity c(gh) = c(g) + ρ(g)c(h). -/
def cocycleRelations [Mul Γ] (ρ : Γ → Matrix n n O) : Set (Γ →₀ Matrix n n O) :=
  {f : Γ →₀ Matrix n n O | ∃ g h : Γ, f = .single (g * h) 1 - .single g 1 - .single h (ρ g)}

/-- A function `c : Γ → Bⁿ` is killed by the cocycle relations of `ρ` if and only if it satisfies
the cocycle identity `c (g * h) = c g + ρ g • c h`. -/
lemma mem_obeying_cocycleRelations [Mul Γ] {ρ : Γ → Matrix n n O} :
    c ∈ obeying (cocycleRelations ρ) B ↔ ∀ g h : Γ, c (g * h) = c g + ρ g • c h := by
  simp only [mem_obeying, cocycleRelations, Set.mem_ofPred_eq, forall_exists_index]
  refine ⟨fun h g k ↦ by simpa [sub_eq_iff_eq_add'] using h _ g k rfl, ?_⟩
  rintro h f g k rfl
  simp [h g k]

/-! ### Maps and monotonicity of relative lengths -/

/-! ### Length bounds over a discrete valuation ring -/

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.IntegralPowerSeries
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral power series over ℂ_p: jets, the chain rule and the exponential

A power series over `ℂ_[p]` is called integral if it comes, through `New.seriesToCp`, from a series
with coefficients in the ring of integers of `ℂ_[p]`.

## Main definitions and results

* `New.mem_range_seriesToCp`: a series in one variable is integral iff all its coefficients have
  norm at most one.
* `New.pderiv_subst`: the chain rule for partial derivatives of a substitution of power series.
* `New.jet_subst_linearSeries`: for a linear substitution `M`, the jet `P(∂) (F ∘ M) (0)` is the jet
  of `F` along the polynomial `New.linSubst M P` obtained from `P` by the transposed substitution.
* `New.expSubst`: the exponential `exp a` of a power series `a` in several variables without
  constant term; it turns finite sums into products (`New.expSubst_add`, `New.expSubst_sum`).
* `New.padicValNat_factorial_mem_Icc`: `n / (p - 1) - v_p(n!)` lies in `[0, K]` for `n < p ^ K`.
* `New.rpow_le_norm_factorial`: the lower bound `p ^ (-n / (p - 1)) ≤ ‖n!‖` for the `p`-adic norm.

Notions from other files:
* `New.jet`: the bilinear pairing `P(∂)F(0)` of a polynomial `P` with a power series `F`, the sum
  over exponents `d` of `d!` times the product of the `d`-th coefficients of `P` and `F`.
* `New.linearSeries`: the linear form `∑ c_i z_i`, as a power series in the variables `z_i`.
* `New.linSubst`: for a matrix `M` over `R`, the `R`-algebra map of polynomial rings that sends
  `X_b` to `∑_t M_(t b) X_t`.

## Relation to the literature

Known results: the chain rule and the functional equation of the exponential for formal power
series, and Legendre's formula for the valuation of a factorial.
-/

/-! ## The inclusion of integral power series -/

/-! ## Integral series, units, partial derivatives and linear forms -/

/-! ## The chain rule and jets of linear substitutions -/

/-! ## The exponential of a series and p-adic norms of factorials -/

section PadicExp

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Nat _root_.Nat _root_.List

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- For `p` prime and `n < p ^ K` one has `n / (p - 1) - K ≤ v_p(n!) ≤ n / (p - 1)`, a consequence
of Legendre's formula. -/
lemma padicValNat_factorial_mem_Icc {n K : ℕ} (hn : n < p ^ K) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := by
  -- By Legendre's formula `n - (p - 1) * v_p(n!)` is the sum of the base `p` digits of `n`. There
  -- are at most `K` digits, each at most `p - 1`.
  have hp1 : 1 < p := hp.out.one_lt
  have legendre : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
    rw [sub_one_mul_padicValNat_factorial, Nat.sub_add_cancel (digit_sum_le p n)]
  have digit_le : ∀ d ∈ p.digits n, d ≤ p - 1 :=
    fun d hd ↦ le_sub_one_of_lt (digits_lt_base hp1 hd)
  have sum_le : (p.digits n).sum ≤ K * (p - 1) :=
    calc (p.digits n).sum ≤ (p.digits n).length * (p - 1) :=
        by simpa using sum_le_card_nsmul _ _ digit_le
      _ ≤ K * (p - 1) := Nat.mul_le_mul_right _ ((digits_length_le_iff hp1 n).2 hn)
  have lower : n ≤ (p - 1) * (padicValNat p n ! + K) := by grind
  have upper : (p - 1) * padicValNat p n ! ≤ n := by omega
  have h_pos : (0 : ℝ) < (p - 1 : ℕ) := cast_pos.2 (Nat.sub_pos_of_lt hp1)
  rw [Set.mem_Icc, sub_le_iff_le_add, ← cast_pred hp.out.pos, div_le_iff₀' h_pos,
    le_div_iff₀' h_pos]
  exact_mod_cast And.intro lower upper

/-- For a prime `p` and a natural number `n`, the norm of `n !` in the `p`-adic complex numbers
`ℂ_[p]` is at least `p ^ (-(n / (p - 1)))`, where the exponent is a real number. -/
lemma rpow_le_norm_factorial {n : ℕ} : p ^ (-(n / (p - 1)) : ℝ) ≤ ‖(n ! : ℂ_[p])‖ := by
  have h_val : (padicValNat p n ! : ℝ) ≤ n / (p - 1) :=
    (padicValNat_factorial_mem_Icc (n.lt_pow_self hp.out.one_lt)).2
  calc (p : ℝ) ^ (-(n / (p - 1)) : ℝ) ≤ p ^ (-(padicValNat p n ! : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (mod_cast hp.out.one_le) (neg_le_neg h_val)
    _ = ‖(n ! : ℂ_[p])‖ := by simp [norm_natCast_eq_inv_pow_padicValNat n.factorial_ne_zero]

end New

end PadicExp

/-! ## Renaming the variables of a jet -/

section JetRename

open _root_.MvPolynomial _root_.Finsupp

/-- The jet pairing `P(∂)F(0)` of a polynomial `P` with a power series `F` is unchanged when both
are renamed along an injective map `e` of variables; `Q` is the renamed polynomial. -/
lemma New.jet_rename {σ τ R : Type} (e : σ ↪ τ) [CommRing R] {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (h : rename e P = Q) (F : MvPowerSeries σ R) :
    jet R Q (F.rename e) = jet R P F := by
  subst h
  induction P using MvPolynomial.induction_on' with
  | monomial d r => simp [rename_monomial, ← embDomain_eq_mapDomain, prod, jet_monomial]
  | add P Q hP hQ => simp [hP, hQ]

end JetRename
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.MeanValueAndTaylor
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Circle means, Taylor series at zero, a power bound, and smooth matrix operations

This file proves mean value facts for circle averages and a halving criterion for upper bounds. It
develops the algebra of Taylor series at 0 of analytic functions and proves an elementary bound of
x^l by a factorial and exponentials. It also gives smoothness rules for matrix operations and
extends analytic germs to globally smooth maps.

The imported notion `New.taylorAtZero f` is the formal power series whose `n`-th coefficient is
`iteratedDeriv n f 0 / n !`, the Taylor series of `f : ℂ → ℂ` at 0.

## Main definitions and results

* `New.taylorAtZero_mul`, `New.taylorAtZero_comp_mul`, `New.eq_of_taylorAtZero_eq`: Taylor series
  at 0 of products and of `z ↦ f (a * z)`; such a series determines an entire function.
* `New.integral_eq_of_circle_mean`: an integral is unchanged when the integrand is replaced by its
  mean over a family of measure preserving maps indexed by the circle `ℝ / ℤ`.
* `New.integral_comp_toCircle_eq_apply_zero`: the mean value property over the unit circle of a
  function holomorphic on the closed unit disc, for the Haar probability measure of `ℝ / ℤ`.
* `New.le_of_halving`: let `c ≥ 0`. A function bounded above is at most `c` if each of its bounds
  can be halved at the points where it exceeds `c`.
* `New.exists_contDiff_eventuallyEq`: a map on a finite-dimensional space that is of class `C^ω`
  at a point agrees near it with a globally smooth map.

## Relation to the literature

The results of this file include the mean value property of holomorphic functions and the fact that
an entire function is determined by its Taylor series at 0.
-/

/-! ## Circle averages, the mean value property and a halving criterion for upper bounds -/

/-!
## Algebra of one-variable Taylor series at 0

For functions analytic at 0 the Taylor series `New.taylorAtZero` respects sums, products, powers and
polynomial expressions (`New.taylorAtZero_add`, `New.taylorAtZero_mul`, `New.taylorAtZero_pow`,
`New.taylorAtZero_eval`); by `New.taylorAtZero_comp_mul` the series of z ↦ f (a z) is the series of
f rescaled by a, and `New.eq_of_taylorAtZero_eq` says that the Taylor series at 0 determines an
entire function.
-/

section TaylorSeries

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.AnalyticAt _root_.Complex

attribute [fun_prop] Differentiable.analyticAt

namespace New

/-- Two entire functions with the same Taylor series at 0 are equal. -/
lemma eq_of_taylorAtZero_eq {f g : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : taylorAtZero f = taylorAtZero g) : f = g := by
  ext z
  -- an entire function is the sum of its Taylor series
  rw [← taylorSeries_eq_of_entire' 0 z hf_diff, ← taylorSeries_eq_of_entire' 0 z hg_diff]
  simp [inv_mul_eq_div, ← coeff_taylorAtZero, h_eq]

end New

end TaylorSeries

/-! ## A bound of x^l by a factorial and an exponential -/

/-!
## Smoothness of matrix operations and extension of analytic germs

Matrices carry the elementwise sup norm. The exponent `N` is any order of smoothness, finite, `∞`
or analytic (`ω`).
-/

section SmoothMatrices

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ContDiff _root_.Matrix.Norms.Elementwise _root_.NormedSpace

namespace New

variable {X l m o : Type*}
  {N : ℕ∞ω} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

/-- A map from a finite-dimensional real normed space to a real normed space that is of class
`C^ω` at `x` (analytic, if the target is complete) agrees near `x` with a globally smooth map. -/
lemma exists_contDiff_eventuallyEq {Y : Type*} [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} {x : X} (hf : ContDiffAt ℝ ω f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds x] f := by
  -- Multiply `f` by a bump function supported in the neighbourhood of `x` where `f` is analytic.
  have h_near : {y : X | ContDiffAt ℝ ω f y} ∈ nhds x := hf.eventually (by simp)
  obtain ⟨b, -, (h_supp : tsupport b ⊆ {y : X | ContDiffAt ℝ ω f y})⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := modelWithCornersSelf ℝ X) x).mem_iff.1 h_near
  refine ⟨fun y ↦ b y • f y, ?_, b.eventuallyEq_one.mono fun y (hy : b y = 1) ↦ by simp [hy]⟩
  refine (contMDiff_of_tsupport fun y hy ↦ ?_).contDiff
  have hf_y : ContDiffAt ℝ ω f y := h_supp (tsupport_smul_subset_left _ _ hy)
  exact b.contMDiffAt.smul (hf_y.contMDiffAt.of_le le_top)

end New

end SmoothMatrices
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.GRHReadable.New.Hall _root_.Real _root_.Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

variable {k}

variable (n)

open scoped _root_.Classical in
/-- The element e_c = ∑ (Ξ_c(1)/|G|)·conj Ξ_c(g)·g of ℂ[G], G = GL_n(k), Ξ_c formed with
`New.faithfulChar`, if c is a label of degree |n|; zero otherwise. -/
def labelIdem : MonoidAlgebra ℂ (GL n k) :=
  let Ξ := (labelChar (faithfulChar k) c).evalGL (n := n)
  if IsLabel (Fintype.card n) c then
    groupAlgElem fun g ↦ Ξ 1 / Nat.card (GL n k) * starRingEnd ℂ (Ξ g)
  else
    0

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)

This file applies descent along a coset to `GL_n(k') ⋊ Gal(k'/k)` for an extension `k'/k` of finite
fields. Here functions on similarity classes of matrices (`New.Hall k`) are multiplied by parabolic
induction. It defines lifts of such functions from `k` to `k'` and proves that they are stable under
differences and products. It then shows that the eigenvalue sums `New.Hall.brauerLift k θ` have
virtual lifts.

## Main definitions and results

* `New.DescendsTo Φ X`: a function Φ on GL_n(k') ⋊ Gal(k'/k) (`New.GalSemidirect`) descends to X,
  that is, Φ(s) = X(s^{ord σ}) on the coset of each σ whose fixed field is the field of X.
* `New.Lift Z F F'`: in each rank, some `Z`-combination of characters of `GL_n(k') ⋊ Gal(k'/k)`
  descends to `F` over `k` and to `F'` over `k'`.
* `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`: lifts are stable under differences, under the
  product, and under pointwise multiplication by the inverse μ (`moebius`; `F.mulMoebius` is F·μ) of
  the constant function 1.
* `New.exists_torus_induced_descendsTo`: the character induced from (k' ⊗ L)ˣ ⋊ Gal(k'/k), for
  [L:k] = m, descends to C_θ·μ over k, where C_θ = `New.Hall.greenCuspidal` k θ.
* `New.exists_lift_brauerLift`: the eigenvalue sum `β_θ = New.Hall.brauerLift k θ` has a virtual
  lift. It is obtained from `New.exists_torus_induced_descendsTo` by recursion on the rank and
  `β_θ = −C_θ ∗ 𝟙`.

Notions from other files:
* `New.Hall.constOne`: The complex-valued function on classes of endomorphisms that takes the value
  1 on every class, in every dimension.
* `New.Hall.rankPart`: The function on similarity classes equal to F on classes of dimension n and
  zero on the others.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsRootChoice` (`Lib.LocalGL.Shintani.CosetRootChoice`): a conjugation-equivariant choice of
  `(ord σ)`-th roots over `σ`.
* `New.induceClassFn` (`Lib.LocalGL.Shintani.CosetRootChoice`): induction of class functions
  along `ρ` over `Γ`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

/-!
## Descent from GL_n(k') ⋊ Gal(k'/k) and lifts under products

`F.evalGL` is the restriction of a function `F` in `New.Hall k` to one `GL_n(k)`, and
`New.virtualChars Z G` is the `Z`-span of the characters of `G`. For levels `b : n → ι`,
`parabolic b` is the subgroup of block upper triangular matrices and `blockHom b i` takes the
diagonal block of level `i`.
-/

section CharacterLifts

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Hall _root_.SemidirectProduct _root_.Function _root_.Fintype _root_.Submodule

variable (k k' Z : Type*)
  {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Finite k] [Algebra k₀ k']
  [Finite k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)}
  (n : Type*) [Fintype n] [DecidableEq n]

/-- The action of Gal(k'/k) on GL_n(k') by group automorphisms, applying the field automorphism
to each matrix entry. -/
noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') :=
  MonoidHom.mk' (fun σ ↦ Units.mapEquiv σ.mapMatrix.toMulEquiv) (by tauto)

/-- The semidirect product GL_n(k') ⋊ Gal(k'/k), the Galois group acting on matrix entries. -/
abbrev GalSemidirect : Type _ := GL n k' ⋊[galActionGL k k' n] Gal(k'/k)

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in
/-- The fixed field of σ ∈ Gal(k'/k) is k₀: the image of k₀ in k' is exactly the set of elements
fixed by σ. -/
abbrev HasFixedField (σ : Gal(k'/k)) : Prop := Set.range (algebraMap k₀ k') = fixedPoints σ

/-- For each σ ∈ Gal(k'/k) with fixed field k₀ and each s over σ in GL_n(k')⋊Gal(k'/k) whose
power s^{ord σ} is γ ∈ GL_n(k₀), Φ(s) = X(γ). -/
def DescendsTo : Prop :=
  ∀ σ : Gal(k'/k), HasFixedField k₀ σ →
    DescendsOnCoset rightHom σ (fun γ : GL n k₀ ↦ inl (γ.map (algebraMap k₀ k'))) Φ X.evalGL

end CharacterLifts

section CharacterLifts

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Hall _root_.SemidirectProduct _root_.Function _root_.Fintype _root_.Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-! ### First properties and examples of lifts -/

/-- Φ descends to a class function F' over k' itself exactly when F' is the restriction of Φ to
GL_n(k'). -/
@[simp]
lemma DescendsTo.iff_comp_inl_eq_evalGL :
    DescendsTo Φ F' ↔ (fun g : GL n k' ↦ Φ (inl g)) = F'.evalGL := by
  constructor
  · -- The fixed field of `σ = 1` is `k'`, and `inl g` is its own root over `1`.
    intro h_desc
    funext g
    have h_fix : HasFixedField k' (1 : Gal(k'/k)) := by
      ext x
      simp [Function.IsFixedPt]
    exact h_desc 1 h_fix (inl g) g (by simp) (by simp)
  · -- The only automorphism whose fixed field is `k'` is `σ = 1`, of order one, so
    -- `s ^ orderOf σ = inl γ` says that `s` is `inl γ`.
    intro h_eq σ hσ s γ hs hγ
    obtain rfl : σ = 1 := σ.ext fun x ↦ hσ.le ⟨x, rfl⟩
    have hs_eq : s = inl (γ.map (algebraMap k' k')) := by simpa using hγ
    simp [hs_eq, ← h_eq]

/-! ### The inverse of the constant function, and characters of degree one -/

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-- The `R`-submodule of functions `c : Γ → T` that become coboundaries in `Bmax ⊗ T`: some `y` in
`Bmax ⊗ T` satisfies `1 ⊗ c g = (j(g) ⊗ ρ(g)) y - y` for all `g` in `Γ`. -/
def crysCocycles : Submodule R (Γ → T) where
  carrier := {c : Γ → T |
    ∃ y : Bmax ⊗[ℤ_[p]] T, ∀ g : Γ, 1 ⊗ₜ c g = tensorAction Bmax (toGp g) (ρ g) y - y}
  add_mem' := by
    rintro c d ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y + z, fun g ↦ ?_⟩
    rw [Pi.add_apply, tmul_add, hy, hz, map_add, sub_add_sub_comm]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a c ⟨y, hy⟩
    -- Apply `A = 1 ⊗ a`, which commutes with `tensorAction` because `ρ g` is `R`-linear.
    let A : End ℤ_[p] (Bmax ⊗[ℤ_[p]] T) := map 1 (a • LinearMap.id)
    refine ⟨A y, fun g ↦ ?_⟩
    have h_comm :
        A (tensorAction Bmax (toGp g) (ρ g) y) = tensorAction Bmax (toGp g) (ρ g) (A y) := by
      simp [A, tensorAction, map_map, LinearMap.comp]
    have h_tmul : A (1 ⊗ₜ c g) = 1 ⊗ₜ (a • c) g := by simp [A]
    rw [← h_tmul, hy, map_sub, h_comm]

/-! ### Weil pairs and potentially crystalline representations -/

variable (Γ) in
/-- An element of Q̄_p is fixed by `toGp g` for `g` near `1`, as its stabiliser is open. -/
lemma eventually_nearOne_apply_eq (c : PadicAlgCl p) : ∀ᶠ g : Γ in nearOne Γ, toGp g c = c := by
  -- The stabiliser of `c` in `Gp p` is open, as `σ ↦ σ • c` is locally constant.
  have h_stab_nhds : {σ : Gp p | σ • c = c} ∈ nhds (1 : Gp p) :=
    (isLocallyConstant_smul c {c}).mem_nhds (one_smul (Gp p) c)
  filter_upwards [Filter.preimage_mem_comap h_stab_nhds] with g hg using hg

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

section Frobenius

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ)

/-- For `γ : R → ℂ_p` and an integer `u`, the Q̄_p-space of `γ`-semilinear maps `f : T → ℂ_p` with,
for each `x`, `f (ρ g x) = χ(g) ^ (-u) • j(g) • f x` for `g` near `1`, where `χ` is the cyclotomic
character. -/
def hodgeTateMaps : Submodule (PadicAlgCl p) (T →ₛₗ[toRingHom γ] ℂ_[p]) where
  carrier := {f : T →ₛₗ[toRingHom γ] ℂ_[p] |
    ∀ x : T, ∀ᶠ g : Γ in nearOne Γ, f (ρ g x) = ((χ g ^ (-u) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • f x}
  add_mem' hf hf' x := by
    filter_upwards [hf x, hf' x] with g hg hg'
    simp [hg, hg']
  zero_mem' := by simp
  smul_mem' c f hf x := by
    -- the algebraic scalar `c` is fixed by `toGp g` for `g` near 1
    filter_upwards [hf x, eventually_nearOne_apply_eq Γ c] with g hg h_fix
    simp [hg, h_fix, Algebra.smul_def c, ← PadicComplex.coe_eq, smul_coe_Cp]

/-- The multiplicity of the Hodge–Tate jump `u` at `γ`: the dimension over Q̄_p (zero if infinite)
of the space `New.Period.hodgeTateMaps ρ γ u`. -/
def jump : ℕ := finrank (PadicAlgCl p) (hodgeTateMaps ρ γ u)

/-- The polynomial `P` over `R` kills `(s, m)`: `ρ` is potentially crystalline and `P`, evaluated
at `linearFrob ρ s m` with the coefficients acting on `T` through `coeffEnd`, is zero on
`Bmax ⊗ T`.

This is the analogue, tested on `Bmax ⊗ T`, of the vanishing of a polynomial at an element acting on
Fontaine's Weil–Deligne representation. -/
def IsKilledBy (s : Γ) (m : ℕ) (P : Polynomial R) : Prop :=
  IsPotentiallyCrystalline ρ ∧ Polynomial.eval₂ (coeffEnd R T) (linearFrob ρ s m) P = 0

end Frobenius

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Period

/-!
## Admissibility: equivariant maps, finer filters, pull-back, Tate twists

* `New.Period.periodTensorMap`, `New.Period.tensorAction_periodTensorMap`: the map `b ⊗ x ↦ b ⊗ f x`
  and the diagonal actions.
* `New.Period.fixedPeriods.periodTensorMap_mem`,
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`: transfer along equivariant maps.
* `New.Period.IsAdmissible.mono`, `New.Period.IsAdmissible.tate_twist`,
  `New.Period.IsPotentiallyCrystalline.comp`: finer filters, Tate twists and pull-back.
-/

section Admissible

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Module _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Multiplicative _root_.TensorProduct.AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

/-! ### The semilinear maps `tensorAction` -/

/-- Applying `tensorAction` (for `(m, g)`, the map `b ⊗ x ↦ (m • b) ⊗ g x` on `B ⊗ T`) for `(n, k)`
and then for `(m, g)` is `tensorAction` for `(m * n, g * k)`. -/
lemma tensorAction_tensorAction (x : B ⊗[ℤ_[p]] T) :
    tensorAction B m g (tensorAction B n k x) = tensorAction B (m * n) (g * k) x := by
  induction x with
  | add y z hy hz => simp only [map_add, hy, hz]
  | _ => simp [tensorAction, mul_smul]

/-! ### Criteria for admissibility and its stability -/

/-! ### Pull-back and the filter of elements near 1 -/

end Admissible

/-!
## The action on B ⊗ T in the coordinates of a basis of T

* `New.Period.coordAction`: apply `toGp g` to each coordinate, then multiply by the matrix of `ρ g`.
-/

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteMultiplier
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsSaturating end GRHReadable.New.IsSaturating
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite Heisenberg datum, its lattice vacuum and the finite multiplier

This file treats the finite part of the standard Heisenberg model on vectors `ι → 𝔸f E` of finite
adeles of a CM field `E`. The elements `j`, `α` and the character `υ` come from `New.WeilData`, and
`New.ψf` is the standard character. We write `Ô` for `New.Ô E`, `ψ₀` for the complex character
`New.stdLattice.selfDualAddChar E`, z ↦ `ψf (j α ᾱ z)`, `x* y` for `star x ⬝ᵥ y`, and `c₀` for the
integral element `WeilData.traceOne` of `E`, which satisfies `c₀ + star c₀ = 1`. This file builds
the finite Heisenberg datum and its vacuum on the standard lattice. It defines the finite multiplier
`Δ_f` through saturating matrices and proves its laws on the finite unitary group `New.Gf`. It also
proves a lemma that fixes a sign by a congruence modulo `4`.

## Main definitions and results

* `New.stdLattice.isVacuum_finVac`: `New.stdLattice.finVac` is a vacuum (`New.Heisenberg.IsVacuum`)
  for `New.stdLattice.finHeisenberg`. The convolution identity follows from
  `New.stdLattice.finVac_add` and the self-duality of the lattice.
* `New.glMultiplier`, `New.glMultiplier_mul_diagGL_mul`: the multiplier on `GL_ι(𝔸_f)` and its value
  in terms of elementary divisors, from which its laws are read off.
* `New.finMultiplier`: its restriction to the finite unitary group `New.Gf`, with
  `New.finMultiplier_inv`, `New.norm_finMultiplier_sq`, `New.upsilon_mul_finMultiplier` and
  `New.finMultiplier_eq_of_supportedOn`.

Notions from other files:
* `New.WeilData`: Weil data on a CM field E with a primitive 5040th root of unity, so that E/E⁺ is
  unramified at the finite places. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in the
  CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.Heisenberg.IsVacuum`: a vacuum for β and μ is a continuous, integrable, even, real function e
  with e(0) = 1 and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## A sign from a real sum of roots of unity over orbits of order four

`New.eq_one_of_apply_apply_eq_neg` determines a sign from a Gauss-type sum by a congruence modulo
`4`.
-/

namespace New.stdLattice

/-!
## The standard lattice, the character ψ₀ and the finite Heisenberg datum

* `New.stdLattice.semichar`, `New.stdLattice.finVac`: the function `x ↦ ψ₀ (c₀ x* x / 2)`, and the
  same function set to `0` off the lattice.
-/

section FiniteHeisenberg

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.Circle _root_.GRHReadable.New.WeilData

variable (E ι : Type*) [Field E] [CMType E] [WeilData E] [Fintype ι]

/-! ### The lattice and the character -/

variable {E ι}

/-! ### The vacuum and the Heisenberg datum -/

lemma isOfFinOrder_semichar (x : ι → 𝔸f E) : IsOfFinOrder (semichar x) := by
  simpa only [semichar, selfDualAddChar_apply] using isOfFinOrder_ψf _

lemma semichar_eq_one_of_dotProduct_self_eq_zero {x : ι → 𝔸f E} (hx : star x ⬝ᵥ x = 0) :
    semichar x = 1 := by simp [semichar, hx]

end FiniteHeisenberg

/-!
## The twisted lattice indicator as a vacuum

* `New.stdLattice.mem_stdLattice_iff_selfDualAddChar`, `New.integral_selfDualAddChar_stdLattice`:
  the lattice is self-dual for `selfDualAddChar (y* x)`, so `y ↦ selfDualAddChar (x* y)` integrates
  over it to `1` or `0` as `x` lies in it or not.
-/

end New.stdLattice

/-!
## The finite multiplier Δ_f and its laws

The finite part `Δ_f` of the multiplier that normalises the Weil representation. For `g` in
`GL_ι(𝔸_f)` choose `u` with `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`; then `Δ_f g = χ_f (det u)`, where
`χ_f = υ |·|^(-1/2)` and `υ` is the splitting character of the Weil data `New.WeilData`.

* `New.IsSaturating`, `New.IsSaturating.exists_isSaturating`: the relation between `g` and `u`, in a
  form that makes sense over any subring of a ring, and the existence of `u`.
* `New.glMultiplier`, `New.IsSaturating.glMultiplier_eq`, `New.glMultiplier_mul_of_mem`: the
  multiplier on `GL_ι(𝔸_f)`; it does not depend on `u` and is bi-invariant under `GL_ι(Ô)`.
* `New.glMultiplier_mul_diagGL_mul`: its value in terms of the elementary divisors of `g`.

Notions from other files:
* `New.cutGL`: For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of
  GL_n(A).
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.Valued _root_.GRHReadable.New.IsSaturating

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

/-! ### The multiplier on `GL_ι(𝔸_f)` -/

/-! ### The formula in the elementary divisors, and the laws -/

attribute [local simp] _root_.GRHReadable.New.chiAdelic
/-- For an invertible `ι × ι` matrix `γ` over the finite adeles of `E` the squared modulus of the
multiplier `Δ_f γ` (`New.glMultiplier`) is the index of `Ô^ι ∩ γ⁻¹ Ô^ι` in `Ô^ι`, where `Ô^ι` is
the lattice `stdLattice E ι` of integral vectors. -/
lemma norm_glMultiplier_sq (γ : GL ι (𝔸f E)) :
    ‖glMultiplier γ‖ ^ 2 = ((stdLattice E ι).comap γ.val.mulVecLin).relIndex (stdLattice E ι) := by
  -- Both sides are the inverse of the volume of `γ⁻¹ Ô^ι ∩ Ô^ι`.
  let Λ : AddSubgroup (ι → 𝔸f E) := (stdLattice E ι).comap γ.val.mulVecLin.toAddMonoidHom
  have h_vol : latticeMeasure E ι (Λ ∩ stdLattice E ι) = (↑(Λ.relIndex (stdLattice E ι)))⁻¹ :=
    measure_inter_eq_inv_relIndex_add isCompact_stdLattice
      (isOpen_stdLattice.preimage (f := γ.val.mulVec) (by fun_prop)) _ latticeMeasure_stdLattice
  apply inv_injective
  calc (‖glMultiplier γ‖ ^ 2)⁻¹ = (latticeMeasure E ι (Λ ∩ stdLattice E ι)).toReal :=
      (latticeMeasure_inter_eq_glMultiplier γ).symm
    _ = (Λ.relIndex (stdLattice E ι) : ℝ)⁻¹ := by simp [h_vol]

/-! ### The multiplier on the finite unitary group -/

/-- Let E be a CM field with Weil data and g an element of the finite adelic unitary group (gᴴg = 1
in GL_ι(𝔸_f)). Let Δ_f(g) = χ_f(det u), where u is the chosen matrix with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι,
χ_f = υ|·|^(−1/2), and υ is the splitting character of the Weil data. Then |Δ_f(g)|² equals the
index of Ô^ι ∩ g⁻¹Ô^ι in Ô^ι. -/
lemma norm_finMultiplier_sq (g : Gf E ι) :
    ‖finMultiplier g‖ ^ 2 =
      ((stdLattice E ι).comap g.val.val.mulVecLin).relIndex (stdLattice E ι) :=
  norm_glMultiplier_sq g.val

/-- Let E be a CM field with Weil data and g an element of the finite adelic unitary group G_f
(matrices g in GL_ι(𝔸_f) with gᴴg = 1). Let Δ_f(g) = χ_f(det u), where u is the chosen matrix with
uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι, χ_f = υ|·|^(−1/2) on finite ideles, and υ is the splitting character of the
Weil data. Then υ(det g)·Δ_f(g) is the complex conjugate of Δ_f(g), where det g is read as an idele
with component 1 at the infinite places. -/
lemma upsilon_mul_finMultiplier (g : Gf E ι) :
    υ.val (finIdeleIncl g.val.det) * finMultiplier g = conj (finMultiplier g) := by
  -- Both sides are `Δ_f(g⁻¹) = χ_f(det g) Δ_f(g)`, as `det g` has idele norm `1`.
  have h_abs : ideleAbs (finIdeleIncl g.val.det) = 1 := g.finIdeleAbs_det
  rw [← finMultiplier_inv g]
  simp [finMultiplier, glMultiplier_inv, chiFin, h_abs]

end New

namespace New.stdLattice

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

section FockBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε, the complex-linear map from ι×ι matrices to operators on polynomials, u ↦
Σ_{a,b} u_{ab} A_a B_b. It is the derivative of the Weil representation on polynomial vectors
(`New.Fock.hasDerivAt_realWeil`). -/
def weilDeriv : Matrix ι ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ a : ι, ∑ b : ι, (entryLinearMap ℂ ℂ a b).smulRight (glOp ε a b)

end New.Fock

end FockBasic

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

section FockSignProjections

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- For u in the unitary group U(ε), the multiplier `realMultiplier u` has modulus at most
‖u‖^{|ι|}, where ‖u‖ is the operator norm of the matrix of u. -/
theorem norm_realMultiplier_le : ‖realMultiplier u‖ ≤ ‖u.val.val‖ ^ card ι := by
  have h_minor : ‖realMultiplier u‖ ≤ ‖u.val.val‖ ^ card {i // ε i = -1} := by
    simpa only [realMultiplier, RCLike.norm_conj] using norm_principalMinor_le_pow
  -- the exponent may be raised, since `1 ≤ ‖u‖` when `ι` is nonempty
  refine h_minor.trans ?_
  cases isEmpty_or_nonempty ι
  · simp
  · exact pow_le_pow_right₀ (U.one_le_norm u) (card_subtype_le _)

end New.Fock

end FockSignProjections

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.integral_exp_holomorphicCoord`: the reproducing formula for exponentials, a Gaussian
  integral.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum, by these two formulas.
-/

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open _root_.Complex _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

/-! ### The Fock space and its operators -/

/-! ### Differentiating the Heisenberg action -/

/-! ### The polynomial vectors -/

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

section FockTensor

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Function _root_.Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

attribute [local simp] _root_.GRHReadable.New.Fock.pi_normalizedVolume
lemma fockInner_piTensor (w : T → fockSpace ε) :
    fockInner (piTensor v) (piTensor w) = ∏ τ : T, fockInner (v τ) (w τ) := by
  simp [modelInner_apply, prod_mul_distrib, integral_map_equiv, ← integral_fintype_prod_eq_prod,
    MeasurableEquiv.curry_apply_eq]

end FockTensor

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.PrimeDecomposition
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isDualFamily_ratAdeles _root_.GRHReadable.New.isDualFamily_ratMatrices _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Different and prime decomposition of the CM field E = K(ζ)

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`.
`star` is complex conjugation on `E`. This file computes the different of `E`, gives it a purely
imaginary generator, and describes how the primes `p ∤ q₁ d` decompose in `E`. The infinite
places `v` of `E` form a group isomorphic to `Gal(E/K)` and to `(ℤ/q₁)ˣ`, and `v • w` is the
pullback of a finite place `w` along the automorphism `P.galOfPlace s v`. In the comments P'(ζ)
stands for `New.Parameters.relDifferentGen`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; this letter P is not the parameters.

## Main definitions and results

* `New.Parameters.deltaE`, `New.Parameters.star_deltaE`,
  `New.Parameters.differentIdeal_eq_span_deltaE`: the imaginary generator of the different of `E`.
* `New.Parameters.smul_eq_iff_exists_frobElem_pow`: for a prime `p ∤ q₁ d` and `w` above `p`, the
  place `v` sends `w` to `w` exactly when `(v, 1)` is a power of the Frobenius element
  `New.Parameters.frobElem` in the monoid `P.Φ s × ℤ`, and to `w̄` exactly when `(v, -1)` is. For
  such `p`, `New.Parameters.q_eq_pow_orderOf_frobElem` gives the norm of `w`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.q₁`: the number `q₁ = 3 ^ c * 2 ^ s * q₀`, with `c = ⌊log₃ s⌋ + 5`.
* `New.Parameters.Φ`: `P.Φ s` is the group of infinite places of `E`. It is distinct from the bare
  `Φ` of the CM type of `E` (`New.CMType`): `Φ v : E →+* ℂ` is the embedding over `K` inducing `v`.
-/

noncomputable section

namespace New.Parameters

/-!
## Action of automorphisms of ℂ over K on the infinite places of E

An automorphism `σ` of `ℂ` over `K` permutes the embeddings `Φ v` of `E = P.E s` over `K`, which are
indexed by the infinite places `v`.
-/

/-- For an automorphism `σ` of `ℂ` over `K`, the permutation of the infinite places of `E = P.E s`
given by multiplication by the place of the embedding `σ ∘ Φ 1`. Here `Φ v : E →+* ℂ` is the
embedding over `K` chosen at the place `v`, and the places carry the group structure of
`Gal(E/K)` (that of `P.Φ s`). -/
noncomputable def placePerm {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) :=
  Equiv.mulLeft (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s)

lemma placePerm_apply {P : Parameters} {s : ℕ} (σ : Gal(ℂ/P.K)) (v : P.Φ s) :
    placePerm s σ v = (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s) * v := rfl

/-- An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite
place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. -/
lemma apply_Phi_eq_Phi_placePerm {P : Parameters} {s : ℕ} {σ : Gal(ℂ/P.K)}
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ v) x := by
  -- `σ ∘ Φ 1` is an embedding over `K`, so it is `Φ` of the place `v₀` that it induces.
  let φ : P.E s →ₐ[P.K] ℂ := .comp σ ⟨Φ 1, by simp⟩
  let v₀ : P.Φ s := .mk (RingHom.comp σ (Φ 1))
  have h_emb : (⟨Φ v₀, by simp⟩ : P.E s →ₐ[P.K] ℂ) = φ := P.algHom_eq_of_mk_eq s (mk_Φ v₀)
  have h_apply (y : P.E s) : Φ v₀ y = σ (Φ 1 y) := DFunLike.congr_fun h_emb y
  rw [placePerm_apply, phi_mul, h_apply, ← phi_mul, one_mul]

/-!
## The different of E and an imaginary generator

A primitive `q₁`-th root of unity generates `𝓞 E` over `𝓞 K`, and P'(ζ) generates the different of
`E/K`.
-/

section Different

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Finset _root_.Finset _root_.IntermediateField _root_.IsCyclotomicExtension _root_.NumberField _root_.Polynomial _root_.Algebra _root_.Ideal.Algebra _root_.NumberField.InfinitePlace _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.NeZero _root_.GRHReadable.New.QuadField _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap

variable {P : Parameters} {s : ℕ} {z : 𝓞 (E P s)}

/-! ### The integers `ζ`, `(1 + √-d) / 2` and `√-d` of `E`, and a root of unity of order `5040` -/

/-! ### The different of `E/K` at a primitive `q₁`-th root of unity -/

/-! ### Summary for a primitive root of unity -/

/-! ### The generator P'(ζ) and the different of `E` -/

/-! ### The imaginary generator -/

/-- The product of `differentGenPhase` and the generator `relDifferentGen` of the different of `E/K`
is fixed by complex conjugation. -/
lemma star_differentGenPhase_mul_relDifferentGen :
    star (P.differentGenPhase s * P.relDifferentGen s) = P.differentGenPhase s * P.relDifferentGen
      s :=
  exists_unit_mul_relDifferentGen_real.choose_spec.2

/-- The generator `deltaE` of the different of `E` is purely imaginary: it is the product of a real
element and `√-d`. -/
lemma star_deltaE : star (P.deltaE s) = -P.deltaE s := by
  rw [deltaE_def, ← mul_assoc, star_mul', star_differentGenPhase_mul_relDifferentGen,
    star_sqrtNegDInE,
    mul_neg]

end Different

/-!
## Decomposition of rational primes in E

* `New.Parameters.intValuation_natCast_eq_exp_neg_one`: a prime not dividing `q₁ d` is unramified.
* `New.Parameters.smul_eq_self_iff_of_inert`, `New.Parameters.smul_eq_star_iff_of_inert`,
  `New.Parameters.q_eq_pow_lcm_of_inert`: the case `(p/d) = -1`, where `(p/d)` is `New.chiK d p`.
* `New.Parameters.natCast_dvd_pow_sub_galOfPlaceInt_star`: in that case, for odd `n`, the `pⁿ`-th
  power is modulo `p` complex conjugation followed by the Galois element named by `-pⁿ`.
-/

section Decomposition

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.FiniteField _root_.Algebra _root_.Ideal.Algebra _root_.CharP _root_.ZMod _root_.NeZero _root_.GRHReadable.New.QuadField _root_.Polynomial

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters} {s p : ℕ}

/-! ### The action on finite places and the Frobenius element -/

variable [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {v : P.Φ s} {w w' : FinPlace (P.E s)} {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}

/-! ### Decomposition groups, norms and ramification -/

/-! ### Inert primes and self-conjugate places -/

attribute [local simp] _root_.GRHReadable.New.Parameters.not_dvd_q₁_mul_d_of_inert
/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. An
infinite place `v`, read as an element of `Gal(E/K)`, fixes `w` if and only if `v` is an even power
of the place named by `-p`. -/
lemma smul_eq_self_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Even n := by
  -- the Frobenius element is `(-p, -1)`, and `(-1) ^ n = 1` says that `n` is even
  rw [smul_eq_self_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)]
  simp [h_inert, neg_one_pow_eq_ite]

/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. An
infinite place `v`, read as an element of `Gal(E/K)`, sends `w` to its conjugate `star w` if and
only if `v` is an odd power of the place named by `-p`. -/
lemma smul_eq_star_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = star w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Odd n := by
  -- the Frobenius element is `(-p, -1)`, and `(-1) ^ n = -1` says that `n` is odd
  rw [smul_eq_star_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)]
  simp [h_inert, neg_one_pow_eq_ite]

/-- Let `p` be a prime inert in `K`, that is `(p/d) = chiK P.d p = -1`, let `n` be odd, and let `τ`
be the element of `Gal(E/K)` at the place `P.placeOfInt s (-p ^ n)` of the class of `-pⁿ` in
`(ℤ/q₁)ˣ`. Then `y ^ pⁿ ≡ τ ȳ` modulo `p` for every integer `y` of `E`. -/
lemma natCast_dvd_pow_sub_galOfPlaceInt_star (hp_inert : chiK P.d p = -1) {n : ℕ} (hn : Odd n)
    (y : 𝓞 (P.E s)) :
    (p : 𝓞 (P.E s)) ∣ y ^ p ^ n - galOfPlaceInt (P.placeOfInt s (-p ^ n)) (star y) := by
  -- Modulo `p`, the `n`-th power of Frobenius is `τ` composed with conjugation
  -- (`forall_map_galOfPlaceInt_eq_pow_iff`).
  obtain ⟨w, hp_mem⟩ : ∃ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal :=
    FinPlace.exists_natCast_mem (P.E s) p
  let Q : Type := 𝓞 (P.E s) ⧸ Ideal.span {(p : 𝓞 (P.E s))}
  have : CharP Q p := CharP.quotient _ p (coe_subset_nonunits w.isPrime.ne_top hp_mem)
  let π : 𝓞 (P.E s) →+* Q := Ideal.Quotient.mk _
  have hp_not_dvd_q₁ : ¬p ∣ P.q₁ s :=
    fun h_dvd ↦ not_dvd_q₁_mul_d_of_inert hp_inert (h_dvd.mul_right P.d)
  have h_sign : (chiK P.d p : Q) ^ n * (-1 : ℤ) = 1 := by
    rw [hp_inert, Int.cast_neg, Int.cast_one, hn.neg_one_pow, neg_mul_neg, mul_one]
  have h_frob : π (galOfPlaceInt (P.placeOfInt s (-p ^ n)) (star y)) =
      π (starRingAut (star y)) ^ p ^ n :=
    (forall_map_galOfPlaceInt_eq_pow_iff hp_not_dvd_q₁ π n isIdOrConjWithSign_star).2
      ⟨by rw [neg_one_mul], by rw [h_sign, one_mul]⟩ (star y)
  rw [starRingAut_apply, star_star, ← map_pow] at h_frob
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h_frob.symm)

/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. Then the
norm `w.q` of `w` is `p ^ lcm o 2`, where `o` is the order of the infinite place named by `-p`, that
is of the class of `-p` in `(ℤ/q₁)ˣ`. -/
lemma q_eq_pow_lcm_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    w.q = p ^ (orderOf (P.placeOfInt s (-p))).lcm 2 := by
  rw [q_eq_pow_orderOf_frobElem hp_mem (not_dvd_q₁_mul_d_of_inert h_inert), Prod.orderOf]
  simp [h_inert]

/-! ### Primes congruent to `1` modulo `q₁ d` -/

end Decomposition

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Lengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes, lengths and balanced frames

A filtration `ofSize i` of the ring `A` measures numbers, vectors and matrices on one scale L. It
gives the length of a vector at a point `g` of the unitary group, the induced length on the quotient
Y^(l) along the frame, and balanced frame vectors.

Letters used in this folder: G^(l) = `floorGroup l`, R^(l) = `partialUnitriangularGroup l`,
U_(<l) = `unipotentBelow l`; Y^(l) is the quotient of the vectors orthogonal to the e_b, b < l, by
their span; for a place datum `F` (`New.Floors.PlaceData`), K = `F.boxSet` is its compact set and
M = `F.levelUnit` its modulus; for a gauge `Γ` (`New.Floors.Gauge`), Λ = `Γ.loss` is its constant.

## Guide to this folder

The files of this folder bound the local densities of pairs of frames, at a real place and over the
ring of all finite places of a finite set. Steps 3 to 6 rest on the gains of step 13, which steps 7
to 12 prepare.

1. Gauges, lengths of vectors and balanced frames. `New.Floors.Gauge`, `New.Floors.Size.LengthLeAt`,
   `New.Floors.Size.IsBalanced`.
2. A density is an integral over a position and two frames. `New.Floors.PlaceData.floorForm`,
   `New.Floors.Gauge.integral_psi_mul_floorForm_succ`,
   `New.Floors.Gauge.inner_besselOrbitalIntegral`.
3. The positions are cut into shells by their height; a few factors of the gain pay for the sum over
   the shells. `New.Floors.Gauge.IsShell`, `New.Floors.Gauge.lintegral_le_of_shells`.
4. The finite places, taken together: the decay in the frequency and the mass on the congruence
   subgroup. `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`,
   `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`.
5. The gain in the mass from the fixed vectors, and the resulting system.
   `New.Filling.IsFillingData.exists_intermediateGroup_places`,
   `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem`.
6. The mass at a real place, against the uncut Bessel function.
   `New.Floors.IsCutBessel.norm_floorForm_zero_le`.
7. Plancherel's formula on a quadric, for the pivots and for the vectors after them.
   `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`, `New.Floors.Gauge.lintegral_section_le`,
   `New.Floors.Gauge.parseval_heisenbergMeasure_le`.
8. Depth, and a subspace of large rank that looks the same from both points.
   `New.Floors.PlaceData.depth`, `New.Floors.PlaceData.depthWeight`,
   `New.Floors.PlaceData.commonVectors`.
9. Deep vectors are rare, and long coordinates force depth.
   `New.Floors.Gauge.floorMassLe_depth_pow`,
   `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`.
10. A position of large height has a deep vector after the head.
    `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
    `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`.
11. One frame, along the Heisenberg groups. `New.Floors.Gauge.lintegral_weightedSquareIntegral_le`.
12. A weight made of depths separates the two frames.
    `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
    `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`.
13. The gains at one position: a frequency, two heads, a deep vector.
    `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`,
    `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`,
    `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`.

The equation of a quadric is solved in a block of orthonormal coordinates, in the same way at both
kinds of place (`New.Floors.Place.IsSolvedIn`, `New.Floors.Gauge.exists_blockKernel`). Both pivots
are first moved into one space; their equations are solved in two disjoint blocks, and Plancherel's
formula acts on the orthonormal coordinates off both blocks.

## Main definitions and results

* `New.Floors.Size`, `New.Floors.Size.vecsOfSize`, `New.Floors.Size.HasMatrixSize`: sizes of
  numbers, vectors and matrices.
* `New.Floors.weylRatio`, `New.Floors.coe_weylRatio`: the quotient of two Weyl elements is diagonal.
* `New.Floors.IsOrthogonalBelow`, `New.Floors.CongrBelow`: the vectors of Y^(l) and their lifts.
* `New.Floors.Size.LengthLeAt`, `New.Floors.Size.InducedLengthLe`, `New.Floors.Size.IsBalanced`:
  lengths at a point, induced lengths, balanced vectors.
* `New.Floors.Size.GaugesDifferLe`, `New.Floors.Size.HasShortDual`, `New.Floors.Size.IsHead`: the
  notions compared in `New.Spanning.Frames.TwoGauges`.

Notions from other files:
* `New.Shape.BesselIndex`: the index set of the basis e_a, x_i, z, e*_a (a < ϱ) of V; the x_i and z
  form the middle block.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix `T`; `New.Floors.IsHermitianUnit` says that it is hermitian and invertible, and `T.G` is
  its unitary group.
* `New.BesselIndex.level`, `New.Floors.FloorGroups.floorOf`: e_a has level `a`, the middle block
  level `ϱ`, e*_a level `2ϱ - a`; both e_a and e*_a have floor `a`, z has floor `ϱ` and the x_i have
  floor `ϱ + 1`.
* `New.Shape.Form.partialUnitriangularGroup`: the group R^(l), for l ≤ ϱ + 1 unitriangular on the
  first l vectors of the frame (e_0, …, e_(ϱ-1), e_ϱ = z).
* `New.Shape.Form.unipotentBelow`: the group U_(<l) of the isometries that are unitriangular when
  the basis vectors of floor at least l are all given the middle level `ϱ`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section Size

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin

variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β : A}

/-!
## Sizes, lifts and lengths

The basis is indexed by `𝔰.BesselIndex`: `inl a` is e_a and `eStar a = inr (inr a)` is e*_a
(`a < ϱ`), in hyperbolic pairs.
-/

/-- Sizes for a fixed scale. There are two cases in view. At a real place, a number x has size i if
|x| ≤ L^i, for a fixed number L. At the finite places, x has size i if α^i x is integral, for a
fixed integral unit α. The fields are the rules that the proofs use. -/
structure Size where
  /-- The set A_(i) of numbers of size i. -/
  ofSize : ℕ → Set A
  /-- Sizes add under multiplication: A_(i) A_(j) ⊆ A_(i+j). -/
  mul_mem_ofSize {i j : ℕ} {x y : A} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  /-- A sum of at most r + 1 terms of size i has size i + 1, where r is the rank of the space. -/
  sum_mem_ofSize {i : ℕ} {n : Type} [Fintype n] {f : n → A} :
      Fintype.card n ≤ 𝔰.r + 1 → (∀ a : n, f a ∈ ofSize i) → ∑ a : n, f a ∈ ofSize (i + 1)
  /-- Each of -x and star x has size i exactly when x has. -/
  neg_mem_iff_and_star_mem_iff {i : ℕ} {x : A} :
      (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)
  /-- The elements 0 and 1 have every size. -/
  zero_one_mem_ofSize (i : ℕ) : 0 ∈ ofSize i ∧ 1 ∈ ofSize i
  /-- The entries of the Gram matrix `T.splitGram` and of its inverse have size 1. -/
  splitGram_and_inv_mem :
      (∀ i j : 𝔰.BesselIndex, T.splitGram i j ∈ ofSize 1) ∧
      ∀ i j : 𝔰.BesselIndex, T.splitGram⁻¹ i j ∈ ofSize 1

variable {T} {i j : ℕ}
  {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a : Fin 𝔰.ϱ} {p q : ℕ → Aˣ} {r : Aˣ} {S : Size T}
  {X Z : Matrix l 𝔰.BesselIndex A}

/-! ### Quotients along the frame

For `l ≤ ϱ` the space Y^(l) is the quotient of the vectors orthogonal to e_0, …, e_(l-1) by the span
of these vectors, so e_a lies in Y^(a). Its elements are handled through their lifts. -/

section Lifts

variable {l : ℕ} {ω ω' o : 𝔰.BesselIndex → A}

/-- The vector ω is orthogonal to the e_b, b < l. The product ⟨e_b, ω⟩ is the coordinate of ω at
e*_b. -/
def IsOrthogonalBelow (l : ℕ) (ω : 𝔰.BesselIndex → A) : Prop :=
  ∀ b : Fin 𝔰.ϱ, b.val < l → ω (eStar b) = 0

/-- The vectors ω and ω' differ by an element of the span of the e_b, b < l, for l ≤ ϱ: they are two
lifts of one class. The indices of level at least l are those other than the e_b, b < l. -/
def CongrBelow (l : ℕ) (ω ω' : 𝔰.BesselIndex → A) : Prop :=
  ∀ k : 𝔰.BesselIndex, l ≤ level k → ω' k = ω k

/-- The index e*_b has level 2ϱ - b, which is at least ϱ. -/
lemma le_level_eStar (b : Fin 𝔰.ϱ) : 𝔰.ϱ ≤ level (eStar b : 𝔰.BesselIndex) := by
  change 𝔰.ϱ ≤ 2 * 𝔰.ϱ - b
  lia

/-- For l ≤ ϱ, a basis index of level below l is the index of some e_b, b < l. -/
lemma exists_eq_inl_of_level_lt {k : 𝔰.BesselIndex} (hk : level k < l) (hl : l ≤ 𝔰.ϱ) :
    ∃ b : Fin 𝔰.ϱ, b.val < l ∧ k = inl b := by
  obtain b | (m | b) := k
  · exact ⟨b, by simpa [level] using hk, rfl⟩
  · simpa [level] using hk.trans_le hl
  · exact absurd (hk.trans_le hl) (le_level_eStar b).not_gt

/-- Congruence modulo the e_b, b < l, is reflexive. -/
lemma CongrBelow.refl {A : Type} {𝔰 : Shape} (l : ℕ) (ω : 𝔰.BesselIndex → A) :
    CongrBelow l ω ω :=
  fun _ _ ↦ rfl

/-- For l ≤ ϱ, two vectors that are congruent modulo the e_b, b < l, have the same coordinate at
every e*_b. -/
lemma CongrBelow.apply_eStar {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) (b : Fin 𝔰.ϱ) :
    ω' (eStar b) = ω (eStar b) :=
  h (eStar b) (hl.trans (le_level_eStar b))

/-- Let l ≤ j. An element of R^(j) = `partialUnitriangularGroup j`, which changes each e_b, b < j,
by a combination of the earlier ones, keeps vectors orthogonal to the e_b, b < l, orthogonal to
them. -/
lemma IsOrthogonalBelow.mulVec (hω : IsOrthogonalBelow l ω) (hs : s ∈ partialUnitriangularGroup j)
    (hl : l ≤ j) :
    IsOrthogonalBelow l ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω) := by
  intro b hb
  have h_below (b' : Fin 𝔰.ϱ) (hb' : b' < b) : ω (eStar b') = 0 := hω b' (Nat.lt_trans hb' hb)
  rw [partialUnitriangularGroup_mulVec_eStar hs (hb.trans_le hl) h_below, hω b hb]

/-- Let l ≤ j and l ≤ ϱ = `𝔰.ϱ`, the number of hyperbolic planes. An element `s` of
R^(j) = `partialUnitriangularGroup j` changes each e_b, b < j, by a combination of the earlier ones.
It respects congruence modulo the e_b, b < l: if ω and ω' are congruent, so are `s *ᵥ ω` and
`s *ᵥ ω'`. -/
lemma CongrBelow.mulVec (h : CongrBelow l ω ω') (hs : s ∈ partialUnitriangularGroup j) (hl : l ≤ j)
    (hl_le : l ≤ 𝔰.ϱ) :
    CongrBelow l ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω)
      ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω') := by
  -- In the row k only the columns e_b, b < l, can contribute a difference, and there s vanishes.
  intro k hk
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  obtain hn | hn := le_or_gt l (level n)
  · rw [h n hn]
  · have h_ne : k ≠ n := ne_of_apply_ne level (hn.trans_le hk).ne'
    obtain ⟨b, hb, rfl⟩ := exists_eq_inl_of_level_lt hn hl_le
    have h_entry : s.val.val k (inl b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) k (inl b) :=
      mem_partialUnitriangularGroup.1 hs k (inl b) (hn.le.trans hk)
        (Or.inl ⟨hb.trans_le hl, hn.trans_le hl⟩)
    rw [h_entry, one_apply_ne h_ne, zero_mul, zero_mul]

end Lifts

namespace Size

/-- The vectors of size i for the sizes `S`: all entries have size i. -/
def vecsOfSize (i : ℕ) : Set (n → A) := {v : n → A | ∀ a : n, v a ∈ S.ofSize i}

/-- A matrix has size i for the sizes `S` if all its entries have size i. -/
def HasMatrixSize (i : ℕ) (X : Matrix l n A) : Prop := ∀ (a : l) (b : n), X a b ∈ S.ofSize i

/-- The head p of length j, a sequence of units p₀, …, p_(j-1), is adapted to the scale: the
inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. -/
def IsHead (j : ℕ) (p : ℕ → Aˣ) : Prop :=
  ∀ l : ℕ, l ≤ j → (∏ a ∈ Finset.range l, p a)⁻¹.val ∈ S.ofSize 1

/-- A number of size i has every larger size. -/
lemma mem_ofSize_mono (h : α ∈ S.ofSize i) (hij : i ≤ j := by lia) : α ∈ S.ofSize j := by
  have h_mul : α * 1 ∈ S.ofSize (i + (j - i)) :=
    S.mul_mem_ofSize h (S.zero_one_mem_ofSize (j - i)).right
  rwa [mul_one, Nat.add_sub_of_le hij] at h_mul

/-- A matrix of size i has every larger size. -/
lemma HasMatrixSize.mono (h : S.HasMatrixSize i X) (hij : i ≤ j := by lia) : S.HasMatrixSize j X :=
  fun a b ↦ S.mem_ofSize_mono (h a b) hij

end Size

end Size

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.DefectCount
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dimension of the forms of bounded defect

Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) over a field `K` of characteristic `p`, with
`P = T.P` and `q = T.q = P ^ N`. Exponents are indexed by `(b, s) ∈ Fin k × ZMod N`, and `s` is
called the letter. The defect of an exponent `β` at the letter `i` along the root `(a, a')` is the
linear form `∑ x, T.defectWeight i a a' x * β x`. Pieri's inequalities say that the defects along
the simple roots `(b, b + 1)` are at most `0`.

The forms whose translates by a Levi subgroup with two blocks have bounded defect along the root
between the blocks are counted by flags and lattice points. One substitutes `x ^ m` for the
variables, `m` a power of `q`, and multiplies by one monomial for each class of exponents modulo
`m`. Give the variable `(b, s)` the height `b` for even `s` and `-b` for odd `s`. Among the terms of
all translates of the resulting polynomial by the Levi subgroup, one of least height has defect at
most `0` along the other simple roots, and it occurs in the translate by a representative of a flag,
that is, of a coset of the lower Iwahori subgroup. A shift by an integral vector moves its exponent,
divided by `m`, into the cone of Pieri's inequalities. As `m` grows, the count of these exponents
becomes the volume of the cone cut by a slab, and the share of the cone in a slab is the inverse of
the number of all flags.

## Main definitions and results

* `New.FrobeniusCycle.defectCone`: the real vectors of bounded defect along the simple roots.
* `New.powerPacking`: a family of forms in the `m`-th powers of the variables, packed into one
  polynomial.
* `New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: the dimension of the forms of
  bounded defect is at most a number of flags times the volume of the part of a slab in which
  Pieri's inequalities hold.
* `New.FrobeniusCycle.index_mul_finrank_defectConditions_le`: in large degree, the parahoric index
  times the dimension of the forms of bounded defect is at most `1 + θ` times the number of
  exponents.

Notions from other files:
* `New.parahoric`: The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose
  (i,j) entry lies in the maximal ideal whenever τ(i) < τ(j).
* `New.FrobeniusCycle.defectConditions`: The forms F such that, for every g block diagonal with
  blocks of sizes a', k − a' and every β of defect above h along (a, a') at some letter, the
  coefficient of g·F at β lies in a given ideal I. In this file I = ⊥.
* `levi W (twoBlock k r)`: The block diagonal matrices with blocks r and k − r.
* `degreeSlab k D`: The real vectors β ≥ 0 whose degree ∑_b β(b,s) in each letter s lies in [D
  s − 1, D s].

## Notation

In the count, `m = q ^ j` is a power of `q`. As matrices act transposed, the lower Iwahori subgroup
is used.

## Relation to the literature

Volumes of interlacing regions, Frobenius amplification and counting by leading terms along flags
are known in the literature. Related work: Forrester–Zhang, Corank-1 projections and the randomised
Horn problem, 2021 (after Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over
finite fields, Sém. Bourbaki 430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities,
1996.
-/

/-!
## Forms of bounded defect: flags times the volume of a cone

The lower Iwahori subgroup is `parahoric W Fin.val`.
-/

section FlagsAndVolume

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.Finsupp _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.Filter

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-! ### Powers -/

/-- Let `F u` be forms of degree `n` in each letter `s ∈ ℤ/N`, one for each class `u` of exponents
modulo `m`. They are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`. Here
`γ u = residueExponent a u` is `u` with multiples of `m` added at the index `(a, s)` in each letter
`s`. The terms do not interfere: the coefficient of the packed polynomial at
`m • exponentOf β + γ u` is the coefficient of `F u` at `β`. -/
lemma coeff_powerPacking {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (u : Fin k × ZMod N → Fin m) (β : Exponents N k n) :
    (powerPacking a n m F).coeff (m • exponentOf β + residueExponent a u) = F u β := by
  have h_class (v : Fin k × ZMod N → Fin m) (δ : Exponents N k n)
      (h_eq : m • exponentOf δ + residueExponent a v = m • exponentOf β + residueExponent a u) :
      v = u := by
    ext x
    simpa [Nat.mul_add_mod, residueExponent_mod] using congrArg (· x % m) h_eq
  simp only [powerPacking_apply, expand_polyOfCoeffs, Finset.sum_mul, monomial_mul,
    mul_one, coeff_sum, coeff_monomial]
  rw [Fintype.sum_eq_single u fun v hv ↦
    sum_eq_zero fun δ _ ↦ ite_eq_right fun h_eq ↦ hv (h_class v δ h_eq)]
  simp [(u (a, 0)).pos.ne']

/-! ### Least height -/

/-- Let the height of a variable be its row index at even letters and minus its row index at odd
letters, and let all terms of `f` have height at least that of `α`. In characteristic `T.p`, a
matrix `g` that is lower triangular modulo the maximal ideal multiplies the coefficient of `f` at
`α` by a product of diagonal entries, because it sends each monomial to a multiple of itself plus
monomials of greater height. -/
lemma FrobeniusCycle.coeff_polyAction_of_mem_parahoric (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α)) :
    (T.polyAction g f).coeff α =
      (∏ u : Fin k × ZMod N, T.letterMatrix u.2 g u.1 u.1 ^ α u) * f.coeff α := by
  -- Compare `g` with its diagonal part `diag`; the two differ by terms of greater height.
  let d (u : Fin k × ZMod N) : K := T.letterMatrix u.2 g u.1 u.1
  let diag : MvPolynomial (Fin k × ZMod N) K →ₐ[K] MvPolynomial (Fin k × ZMod N) K :=
    aeval fun u ↦ C (d u) * X u
  have h_diag (f' : MvPolynomial (Fin k × ZMod N) K) :
      (diag f').coeff α = (∏ u : Fin k × ZMod N, d u ^ α u) * f'.coeff α := by
    induction f' using MvPolynomial.induction_on' with
    | monomial γ c =>
      have h_monomial : diag (monomial γ c) = monomial γ ((∏ u, d u ^ γ u) * c) := by
        simp [diag, monomial_eq, Finsupp.prod_pow, mul_pow, prod_mul_distrib, mul_comm,
          mul_left_comm]
      rw [h_monomial, coeff_monomial, coeff_monomial]
      split_ifs with h_eq <;> simp [h_eq]
    | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
  have h_level (u : Fin k × ZMod N) :
      diag (X u) ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (height u) := by
    rw [aeval_X, C_mul_X_eq_monomial]
    exact monomial_mem_gaussFiltration
      (mem_adicFiltration_of_nonpos fun _ ↦ by simp [weight_single])
  -- The gain `1` is weakened to the gain `20⁻¹` of `algHom_sub_mem_of_mem_gaussFiltration`.
  have h_higher (u : Fin k × ZMod N) : T.polyAction g (X u) - diag (X u) ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (height u + 20⁻¹) := by
    simpa [diag] using IsRealFiltration.antitone (by linarith)
      (T.polyAction_X_sub_mem_gaussFiltration hg h_height u)
  have h_gain : T.polyAction g f - diag f ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α + 20⁻¹) :=
    (algHom_sub_mem_of_mem_gaussFiltration diag _ hf h_level _ h_higher C_mem_gaussFiltration).right
  -- As `T.sqrtPrime = 0`, a coefficient of positive order vanishes.
  have sqrtPrime_eq_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  have h_dvd : T.sqrtPrime ^ ⌈weight height α + 20⁻¹ - weight height α⌉₊ ∣
      (T.polyAction g f - diag f).coeff α :=
    mem_adicFiltration_iff.1 (mem_gaussFiltration_iff.1 h_gain α)
  simpa [sqrtPrime_eq_zero, sub_eq_zero, h_diag] using h_dvd

/-- Let `L = levi W τ` be the group of matrices whose entry `(b, c)` vanishes for `τ b ≠ τ c`, and
let `R` represent the right cosets in `L` of its intersection with the lower Iwahori subgroup
`parahoric W Fin.val` of matrices that are lower triangular modulo the maximal ideal. Some translate
of a polynomial `f ≠ 0` by an element `x` of `R` has an exponent `α` of defect at most `0` along all
simple roots `(b, b + 1)` with `τ b = τ (b + 1)`, at all letters. -/
lemma FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos (T : FrobeniusCycle N W K)
    [CharP K T.p] {τ : Fin k → ℕ} {R : Set (levi W τ)}
    (hR : IsComplement ((parahoric W Fin.val).subgroupOf (levi W τ) : Set (levi W τ)) R)
    {f : MvPolynomial (Fin k × ZMod N) K} (hf : f ≠ 0) :
    ∃ (x : R) (α : Fin k × ZMod N →₀ ℕ), (T.polyAction x f).coeff α ≠ 0 ∧
      ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → τ b = τ b' →
        weight (T.defectWeight i b b') α ≤ 0 := by
  -- Take a term of least height among all translates of `f` by `L`. It occurs at a representative,
  -- and `weight_defectWeight_nonpos_of_least` applies to each simple root inside a block.
  let height (y : Fin k × ZMod N) : ℝ := if T.isEven y.2 then y.1 else -y.1
  let S : Set (Fin k × ZMod N →₀ ℕ) := {α | ∃ g ∈ levi W τ, (T.polyAction g f).coeff α ≠ 0}
  have h_finite : S.Finite := (finite_of_degree_le f.totalDegree).subset fun α ⟨g, _, hα⟩ ↦
    (le_totalDegree (MvPolynomial.mem_support_iff.2 hα)).trans (T.totalDegree_polyAction_le g f)
  have h_nonempty : S.Nonempty :=
    (MvPolynomial.support_nonempty.2 hf).imp fun α hα ↦ ⟨1, one_mem _, by simpa using hα⟩
  obtain ⟨α, ⟨g, hg, hα⟩, h_min⟩ := Set.exists_min_image S (weight height) h_finite h_nonempty
  have h_least (g' : GL (Fin k) W) (hg' : g' ∈ levi W τ) :
      T.polyAction g' f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α) :=
    fun α' ↦ mem_adicFiltration_of_nonpos fun hα' ↦ sub_nonpos.2 (h_min α' ⟨g', hg', hα'⟩)
  -- Write `g = y x` with `y` lower triangular modulo the maximal ideal and `x` in `R`. No term of
  -- the translate by `x` has smaller height, so the coefficient for `g` is a multiple of the one
  -- for `x`.
  obtain ⟨⟨y, x⟩, hyx⟩ := hR.2 ⟨g, hg⟩
  have h_occurs : (T.polyAction x f).coeff α ≠ 0 := by
    rw [show g = y * x from congrArg Subtype.val hyx.symm, map_mul, AlgHom.mul_apply,
      T.coeff_polyAction_of_mem_parahoric (Subgroup.mem_subgroupOf.1 y.2) (fun _ ↦ rfl)
        (h_least x x.val.property)] at hα
    exact right_ne_zero_of_mul hα
  refine ⟨x, α, h_occurs, fun i b b' hb h_block ↦ ?_⟩
  have h_ne : b ≠ b' := fun h_eq ↦ by simp [h_eq] at hb
  have h_step (s : ZMod N) : height (T.rootVar b b' s) - height (T.rootVar b' b s) = 1 := by
    cases h_even : T.isEven s <;> simp [height, rootVar, h_even, ← hb]
  refine T.weight_defectWeight_nonpos_of_least i h_ne h_step (fun g' hg' ↦ ?_) h_occurs
  rw [← AlgHom.mul_apply, ← map_mul]
  exact h_least _ (mul_mem (rootSL_le_levi h_block hg') x.val.property)

/-! ### The shift -/

/-- The slab `degreeSlab k D` is the set of vectors `β ≥ 0` with degree `∑ b, β (b, s)` in
`[D s - 1, D s]` for each letter `s`. Let `h ≥ 0`, and let `σ ≥ 0` lie in `T.defectCone a (-1)`.
Adding `h σ` to a vector `β` of `T.defectCone a h` in the slab of degrees in `[d - 1, d]` gives a
vector of `T.defectCone a 0` in the slab whose degrees are raised by those of `h σ`. -/
lemma FrobeniusCycle.smul_add_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} {σ β : Fin k × ZMod N → ℝ} {h d : ℝ} (h_factor : 0 ≤ h)
    (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hβ : β ∈ T.defectCone a h ∩ degreeSlab k fun _ : ZMod N ↦ d) :
    h • σ + β ∈
      T.defectCone a 0 ∩ degreeSlab k fun s : ZMod N ↦ d + ∑ b : Fin k, (h • σ) (b, s) := by
  obtain ⟨h_cone, h_nonneg, h_deg⟩ := hβ
  refine ⟨fun i b b' hb ↦ ?_, add_nonneg (smul_nonneg h_factor hσ_nonneg) h_nonneg, fun s ↦ ?_⟩
  · have hβ_le : T.defectWeight i b b' ⬝ᵥ β ≤ if b = a then h else 0 := h_cone i b b' hb
    have hσ_le : h * T.defectWeight i b b' ⬝ᵥ σ ≤ h * if b = a then -1 else 0 :=
      mul_le_mul_of_nonneg_left (hσ_cone i b b' hb) h_factor
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ite_self]
    split_ifs at hβ_le hσ_le <;> linarith
  · obtain ⟨h_low, h_up⟩ := h_deg s
    simp only [Pi.add_apply, sum_add_distrib]
    constructor <;> linarith

/-! ### The count -/

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root
`(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `m` be a power of `q`, let
`a' = a + 1` and `2 (k + 1) ≤ t`, let `L = levi W (twoBlock k a')` be the group of block diagonal
matrices with blocks `a'` and `k - a'`, and let `g ∈ L`. Let the `F u` lie in the space of forms of
degree `n` in each letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at
every exponent of defect above `3 t` along `(a, a')` at some letter. Pack them into
`powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where `γ u = residueExponent a u` is the vector
`u` of residues modulo `m` with `m (k - ⌊(∑ b, u (b, s)) / m⌋)` added at each index `(a, s)`. If an
exponent `α` of the translate of this polynomial by `g` has defect at most `0` along the simple
roots `(b, b + 1)` inside the blocks, then `α / m` has degree in `[n + k, n + k + 1]` in each letter
and lies in `T.defectCone a (4 t)`: its defect is at most `4 t` along `(a, a')` and at most `0`
along the other simple roots. -/
lemma FrobeniusCycle.div_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') {n m j : ℕ} (hm : m = T.q ^ j)
    {t : ℝ} (ht : 2 * (k + 1) ≤ t) {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ (3 * t))
    {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k a')) {α : Fin k × ZMod N →₀ ℕ}
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (h_nonpos : ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → twoBlock k a' b = twoBlock k a' b' →
      weight (T.defectWeight i b b') α ≤ 0) :
    (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 := by
  have hm_pos : (0 : ℝ) < m := by simpa [hm] using pow_pos (one_pos.trans T.one_lt_q) j
  refine ⟨fun i b b' hb ↦ ?_, fun _ ↦ by positivity, fun s ↦ ?_⟩
  · have h_dot : (T.defectWeight i b b' ⬝ᵥ fun y ↦ (α y : ℝ) / m) =
        weight (T.defectWeight i b b') α / m := by
      simp [dotProduct, weight_eq_sum, sum_div, mul_div_assoc', mul_comm]
    rw [h_dot, div_le_iff₀' hm_pos]
    split_ifs with hba
    · obtain rfl : b' = a' := by omega
      rw [hba]
      calc weight (T.defectWeight i a b') α ≤ m * (3 * t + 2 * (k + 1)) :=
            T.weight_defectWeight_le_of_coeff_polyAction_powerPacking hm hF hg hα i
        _ ≤ m * (4 * t) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    · have h_block : twoBlock k a' b = twoBlock k a' b' := by grind [twoBlock, Fin.val_inj]
      simpa using h_nonpos i b b' hb h_block
  · obtain ⟨h_low, h_up⟩ := T.sum_mem_Icc_of_coeff_polyAction_powerPacking hm hα s
    rw [← sum_div, ← cast_sum, Set.mem_Icc, le_div_iff₀' hm_pos, div_le_iff₀' hm_pos,
      add_sub_cancel_right]
    beta_reduce
    exact ⟨mod_cast h_low, mod_cast h_up⟩

open _root_.Pointwise in
/-- Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) from the local ring `W` to the field `K` of
characteristic `T.p`. It consists of ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with
`ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. Here `P = T.P` is a power of `T.p`, the residue field
of `W` has `q = T.q = P ^ N` elements, and the letters are alternately even and odd (`T.isEven`). A
matrix `g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear
substitution `T.polyAction g`. In the letter `s` it is given by `ι s g` for even `s` and by `ι s` of
the inverse transpose of `g` for odd `s`. Let `β` be a vector indexed by `(b, s) ∈ Fin k × ZMod N`.
Its defect at the letter `i` along the root `(b, b')` is the linear form with coefficients
`T.defectWeight i b b'`, namely `β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q -
1)`. The sign is `+` at even `s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `m`
be a power of `q`, let `a' = a + 1` and `t ≥ 2 (k + 1)`. Let `L = levi W (twoBlock k a')` be the
group of block diagonal matrices with blocks `a'` and `k - a'`. Let
`S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each letter whose
translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent whose defect
along `(a, a')` is above `3 t` at some letter. Let `σ ≥ 0` be an integral vector of defect at most
`-1` along `(a, a')` and at most `0` along the other simple roots. Let `D s` be `n + k + 1` plus the
degree of `4 t σ` in the letter `s`. Then `m ^ (k N) * dim S` is at most a product of two factors.
The first is the index in `L` of its intersection with the lower Iwahori subgroup
`parahoric W Fin.val`: the matrices whose `(i, j)` entry lies in the maximal ideal when `i < j`. The
second is the number of points of `m⁻¹ ℤ ^ (k N)` in the cone `T.defectCone a 0` of Pieri's
inequalities, cut by the slab of vectors `β ≥ 0` with degrees in `[D s - 1, D s]`. This cone
consists of the vectors whose defect is at most `0` along all simple roots `(b, b + 1)` at all
letters. -/
lemma FrobeniusCycle.finrank_defectConditions_mul_pow_le (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t)
    {m j : ℕ} (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) {D : ZMod N → ℝ}
    (hD : D = fun s : ZMod N ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)) :
    finrank K (T.defectConditions n a a' ⊥ (3 * t)) * m ^ card (Fin k × ZMod N) ≤
      (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
        Nat.card ↥((T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
            Set (Fin k × ZMod N → ℝ))) := by
  -- Pack `m ^ (k N)` forms into one polynomial and list the coefficients of its translates by
  -- representatives `R` of the flags at the exponents `α` with `4 t σ + α / m` in `Λ`. This linear
  -- map is injective.
  set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
  set Λ : Set (Fin k × ZMod N → ℝ) := Y ∩ (m : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) : Set (Fin k × ZMod N → ℝ))
  set S : Submodule K (Exponents N k n → K) := T.defectConditions n a a' ⊥ (3 * t)
  have : Finite (IsLocalRing.ResidueField W) := T.finite_residueField
  have hm_pos : 0 < m := by simpa [hm] using pow_pos (pos_of_gt (mod_cast T.one_lt_q : 1 < T.q)) j
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨R, hR, -⟩ :=
    ((parahoric W Fin.val).subgroupOf (levi W (twoBlock k a'))).exists_isComplement_right 1
  have : Fintype R := hR.finite_right.fintype
  have : Fintype Λ := ((ZSpan.setFinite_inter _ (isBounded_inter_degreeSlab ..)).subset
    (inf_le_inf_left _ (ZSpan.smul _ (NeZero.ne _)).le)).fintype
  let pack : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
    powerPacking a n m ∘ₗ S.subtype.compLeft _
  -- The exponent `m (y - 4 t σ)` of a point `y` of `Λ`, with negative entries replaced by `0`.
  let expAt (y : Λ) : Fin k × ZMod N →₀ ℕ :=
    equivFunOnFinite.symm fun z ↦ ⌊(y.val z - 4 * t * σ z) * m⌋₊
  let Φ : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] R × Λ → K :=
    LinearMap.pi fun (x, y) ↦ lcoeff K (expAt y) ∘ₗ (T.polyAction x).toLinearMap ∘ₗ pack
  suffices h_ker : ∀ F : (Fin k × ZMod N → Fin m) → S, Φ F = 0 → F = 0 by
    simpa [relIndex, ← hR.card_right, mul_comm, finrank_pi_fintype] using
      Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 h_ker)
  intro F hF
  ext u β
  by_contra hβ
  have h_ne : powerPacking a n m (fun v ↦ (F v).val) ≠ 0 := fun h_zero ↦ hβ <| by
    simpa [h_zero] using (coeff_powerPacking (a := a) (F := fun v ↦ (F v).val) u β).symm
  obtain ⟨x, α, hα, h_nonpos⟩ := T.exists_coeff_ne_zero_weight_defectWeight_nonpos hR h_ne
  have h_cone : (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 :=
    T.div_mem_defectCone_inter_degreeSlab ha hm (mod_cast ht) (fun v ↦ (F v).property)
      x.val.property hα h_nonpos
  -- The shifted point lies in `Y`; as the shift is integral it lies in `Λ`, so the coefficient at
  -- `α` is an entry of `Φ F = 0`.
  have h_lattice : (4 * t : ℝ) • σ + (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈ Λ := by
    refine ⟨by simpa only [Y, hD] using
      T.smul_add_mem_defectCone_inter_degreeSlab (by positivity) hσ_cone hσ_nonneg h_cone,
      BoxIntegral.unitPartition.mem_smul_span_iff.2 fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := hσ_int y
    exact ⟨m * (4 * t * z) + α y, by simp [hz, field]⟩
  have h_exp : expAt ⟨_, h_lattice⟩ = α := by ext z; simp [expAt, field]
  have h_entry : (T.polyAction x (pack F)).coeff (expAt ⟨_, h_lattice⟩) = 0 :=
    congrFun hF (x, ⟨_, h_lattice⟩)
  exact hα (by rwa [h_exp] at h_entry)

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root
`(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `a' = a + 1` and `t ≥ 2 (k + 1)`,
and let `L = levi W (twoBlock k a')` be the group of block diagonal matrices with blocks `a'` and
`k - a'`. Let `S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each
letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of
defect above `3 t` along `(a, a')` at some letter. There are degrees `D s` in
`[1, n + 4 t P ^ (2 a')]` such that `dim S` is at most the index in `L` of its intersection with the
lower Iwahori subgroup `parahoric W Fin.val` of matrices that are lower triangular modulo the
maximal ideal, times the volume of the cone `T.defectCone a 0` of Pieri's inequalities (defect at
most `0` along all simple roots `(b, b + 1)` at all letters) cut by the slab of vectors `β ≥ 0` with
degrees in `[D s - 1, D s]`. -/
lemma FrobeniusCycle.exists_finrank_defectConditions_le_volume (T : FrobeniusCycle N W K)
    [CharP K T.p] {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) :
    ∃ D : ZMod N → ℝ,
      (∀ s : ZMod N, D s ∈ Set.Icc 1 (n + 4 * t * T.P ^ (2 * a'.val) : ℝ)) ∧
      finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
        (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab k D) := by
  obtain ⟨σ, hσ_cone, hσ_nonneg, hσ_int, hσ_le⟩ := T.exists_mem_defectCone_sum_le a
  let D (s : ZMod N) : ℝ := n + k + 1 + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
  refine ⟨D, fun s ↦ ?_, ?_⟩
  · have h_shift : 4 * t * ∑ b : Fin k, σ (b, s) ≤ 4 * t * (T.P ^ (2 * a'.val) - 1) := by
      grw [hσ_le s, ha]
    have h_nonneg : 0 ≤ 4 * t * ∑ b : Fin k, σ (b, s) :=
      mul_nonneg (by positivity) (sum_nonneg fun b _ ↦ hσ_nonneg (b, s))
    have ht_real : (2 * (k + 1) : ℝ) ≤ t := mod_cast ht
    simp only [D, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    constructor <;> linarith
  -- The set `Y` is bounded and convex, so the number of its points in `m⁻¹ ℤ ^ (k N)`, divided
  -- by `m ^ (k N)`, tends to its volume. It suffices to bound the dimension along `m = q ^ j`.
  set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
  have h_meas : MeasurableSet Y := by
    simp only [Y, defectCone, degreeSlab, dotProduct]
    measurability
  have h_frontier : volume (frontier Y) = 0 :=
    (T.convex_defectCone_inter_degreeSlab a 0 D).addHaar_frontier _
  have h_limit := Filter.Tendsto.const_mul
    ((parahoric W Fin.val).relIndex (levi W (twoBlock k a')) : ℝ)
    (tendsto_card_div_pow_atTop_volume Y (isBounded_inter_degreeSlab ..) h_meas h_frontier)
  refine ge_of_tendsto_of_frequently h_limit
    (frequently_atTop'.2 fun j ↦ ⟨T.q ^ j, j.lt_pow_self (mod_cast T.one_lt_q), ?_⟩)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos (mod_cast pow_pos (one_pos.trans T.one_lt_q) j) _),
    ← cast_pow, ← cast_mul, ← cast_mul, cast_le]
  exact T.finrank_defectConditions_mul_pow_le ha n ht rfl hσ_cone hσ_nonneg hσ_int rfl

end New

end FlagsAndVolume

/-! ## The volume of a slab and the dimension of the forms of bounded defect -/

section BoundedDefect

open _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- The image of `ν` under `New.permStep` with trivial permutations, that is, the vector
`± (P ν (b, s + 1) - ν (b, s))` with the sign `+` at even letters, has defect at most `0` along all
simple roots if and only if `ν` lies in `New.pieriCone`, the cone of Pieri's inequalities in the
coordinates `ν`. The index `a'` does not matter, as the bound is `0` at every root. -/
lemma FrobeniusCycle.permStep_mem_defectCone_iff (T : FrobeniusCycle N W K) {a' : Fin k}
    (ν : Fin k × ZMod N → ℝ) :
    permStep T.isEven T.P 1 ν ∈ T.defectCone a' 0 ↔ ν ∈ pieriCone T.isEven (T.P : ℝ) := by
  change (∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      T.defectWeight i b b' ⬝ᵥ permStep T.isEven T.P 1 ν ≤ if b = a' then (0 : ℝ) else 0) ↔
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      permStep T.isEven T.P 1 ν ((if T.isEven i then b' else b), i) ≤ ν (b, i) - ν (b', i)
  refine forall₄_congr fun i b b' hb ↦ ?_
  rw [defectWeight_dotProduct_permStep, ite_self, sub_nonpos, rootVar]

/-- For a Frobenius cycle `T` with `q = T.P ^ N`, the cone `T.defectCone a 0` of Pieri's
inequalities fills the part `∏ (q - 1) / (q ^ (l + 1) - 1)`, over `l < k`, of the volume of every
slab of vectors `β ≥ 0` with degrees in `[D s - 1, D s]`. -/
lemma FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} (D : ZMod N → ℝ) :
    (∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1)) *
      volume.real (T.defectCone a 0 ∩ degreeSlab k D) = volume.real (degreeSlab k D) :=
  prod_mul_volume_real_inter_degreeSlab T.one_lt_P D T.permStep_mem_defectCone_iff

/-- Few forms have bounded defect. Let `T` be a Frobenius cycle from the local ring `W` to the field
`K` of characteristic `T.p`: ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with
`ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. Here `P = T.P` is a power of `T.p`, the residue field
of `W` has `q = T.q = P ^ N` elements, and the letters are alternately even and odd (`T.isEven`). A
matrix `g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear
substitution `T.polyAction g`, given in the letter `s` by `ι s g` for even `s` and by `ι s` of the
inverse transpose of `g` for odd `s`. The defect of a vector `β` indexed by
`(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root `(b, b')`, is the linear form with
coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `a' = a + 1` and `t ≥ 2 (k + 1)`,
and let `L = levi W (twoBlock k a')` be the group of block diagonal matrices with blocks `a'` and
`k - a'`. Let `S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each
letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of
defect above `3 t` along `(a, a')` at some letter. Let `θ ≤ 1`, and let `n > 0` satisfy
`8 N k t P ^ (2 a') ≤ θ n`. Then the index in `GL_k(W)` of the parahoric subgroup of these blocks
(upper right block in the maximal ideal) times `dim S` is at most `1 + θ` times the number of
`N`-tuples of monomials of degree `n` in `k` variables. -/
lemma FrobeniusCycle.index_mul_finrank_defectConditions_le (T : FrobeniusCycle N W K) {a a' : Fin k}
    [CharP K T.p] (ha : a.val + 1 = a') {n t : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 2 * (k + 1) ≤ t)
    (hθ : θ ≤ 1) (h_large : 8 * N * k * t * T.P ^ (2 * a'.val) ≤ θ * n) :
    (parahoric W (twoBlock k a')).index * finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
      (1 + θ) * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- The index times the number of flags of the Levi subgroup is at most the number of all flags,
  -- which cancels the share of the cone in the slab. The degrees of the slab are at most `n + E`.
  obtain ⟨D, hD, h_flags⟩ := T.exists_finrank_defectConditions_le_volume ha n ht
  set E : ℝ := 4 * t * T.P ^ (2 * a'.val) with hE_def
  have hE_le : 2 * N * k * E ≤ θ * n := by linarith
  have hE : 0 ≤ E := by positivity
  have hn_real : (0 : ℝ) < n := cast_pos.2 hn
  have h_deg (s : ZMod N) : D s ≤ rexp (E / n) * n :=
    calc D s ≤ (E / n + 1) * n := (hD s).2.trans_eq (by field)
      _ ≤ rexp (E / n) * n := mul_le_mul_of_nonneg_right (add_one_le_exp _) hn_real.le
  clear_value E -- the estimates below treat `E` as an atom
  obtain _ | k' := k
  · exact a.elim0
  let x : ℝ := N * (k' * (E / n))
  have h_exp : rexp x ≤ 1 + θ := by
    have hx_le : 2 * x ≤ θ :=
      calc 2 * x = 2 * N * k' * E / n := by ring
        _ ≤ 2 * N * (k' + 1 : ℕ) * E / n := by gcongr; exact k'.le_succ
        _ ≤ θ := (div_le_iff₀ hn_real).2 hE_le
    have h_bound : rexp x ≤ 1 + x * 2 := by
      simpa [one_add_one_eq_two] using
        exp_bound' (show 0 ≤ x by positivity) (show x ≤ 1 by linarith) one_pos
    linarith
  calc ((parahoric W (twoBlock (k' + 1) a')).index *
          finrank K (T.defectConditions n a a' ⊥ (3 * t)) : ℝ)
      ≤ (parahoric W (twoBlock (k' + 1) a')).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock (k' + 1) a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by grw [h_flags, mul_assoc]
    _ ≤ volume.real (degreeSlab (k' + 1) D) := by
        grw [T.index_mul_relIndex_le, T.prod_mul_volume_defectCone_inter_degreeSlab]
    _ ≤ rexp x * (n ^ k' / k' !) ^ N := by
        refine (ENNReal.toReal_le_of_le_ofReal (b := ((rexp (E / n) * n) ^ k' / k' !) ^ N)
          (by positivity) ?_).trans_eq ?_
        · rw [ENNReal.ofReal_pow (by positivity), ← enorm_of_nonneg (by positivity)]
          exact volume_degreeSlab_le h_deg
        · rw [mul_pow, mul_div_assoc, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    _ ≤ (1 + θ) * Fintype.card (Monomials (Fin (k' + 1)) n) ^ N := by
        gcongr
        · exact (exp_pos _).le.trans h_exp
        · exact pow_div_factorial_le_card_monomials k' n

end New

end BoundedDefect
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.Edges
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteIndexGeneralLinearGroupFinParahoricOfFiniteResidueField _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Edges, halfway lattices and duality

An edge is a pair of lattices `L' ⊆ L` with `p L ⊆ L'` and `L / L'` of dimension `r` over the
residue field; `L'` is its origin. Let `w ^ 2 = p`, and consider forms of degree `n` in each of `N`
letters, with `k` variables in each letter. In a basis of `L'` adapted to the edge, the forms that
are integral for the lattice `L' + w L`, times `w ^ (-n N / 2)`, have as basis the normalized
monomials `w ^ (-depth β) z ^ β`, where the depth is the degree in the deep variables
(`New.FrobeniusCycle.deepIndicator`). This module of forms is the halfway lattice of the edge. The
file works with coefficient vectors in the normalized monomials, so the halfway lattice is the
module of all vectors.

* `New.monomialLattice`, `New.dividedPowerLattice`: the spans `H ⊇ H°` of the monomials `z ^ β` and
  of the `(n! ^ N / β!) z ^ β`; both are stable under `GL_k(W)`.
* `New.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from
  `L'`.
* `New.FrobeniusCycle.IsEdgePairing`: weights of a pairing for which `ρ(g)` and `ρ(gᵀ)` are adjoint;
  it pairs the halfway lattices of an edge and its dual.
* `New.FrobeniusCycle.edgeRestriction`, `New.FrobeniusCycle.originFunctions`: functions on origins
  as functions on edges, and the functions on edges that depend only on the origin.
* `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`,
  `New.FrobeniusCycle.mulVec_mulVec_eq_self_of_mem_originFunctions`: if every edge occurs, these
  functions form a direct summand, in which the integral functions on origins have small colength.
* `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms`,
  `New.FrobeniusCycle.IsEdgePairing.pow_dvd_pairing_letterRep`: vectors in `allEdgesForms` have
  coefficients divisible by a power of `w` at monomials of large defect, and pair with these
  monomials to multiples of a power of `w`.

Notions from other files:
* `New.FrobeniusCycle`: a prime `p`, ring maps from `W` to `O` indexed by the letters `s ∈ ℤ/N`,
  which are alternately even and odd, and an element `w` of `O` with `w ^ 2 = p`.
* `New.FrobeniusCycle.letterRep`: the matrix `ρ(g)` of `g ∈ GL_k(W)` on coefficient vectors. It
  substitutes the image of `g` in even letters and of its inverse transpose in odd letters;
  `ρ(g) h` is the translate of `h` by `g`.
* `New.twoBlock`: the blocks of sizes `r` and `k - r`; `New.parahoric`, `New.levi`: the stabilizer
  of the edge and the block diagonal subgroup.
* `New.FrobeniusCycle.translatesIn`: vectors whose translates by a Levi subgroup have coefficients
  in an ideal at a set of monomials. Two cases are `New.FrobeniusCycle.deepForms` (no translate has
  a monomial of depth below a bound) and `New.FrobeniusCycle.defectConditions`.
* `New.FrobeniusCycle.defectWeight`: real weights on the two variables of a root in each letter; the
  defect of a monomial is its weighted degree, and `defectConditions` is the condition on block
  diagonal translates at the monomials of large defect.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Function _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal

/-! ### Linear algebra and divisibility -/

/-- Elementary divisors of a matrix `J` over a valuation domain with at least as many rows as
columns, as witnessed by an embedding `ι` of the column indices in the row indices: there are an
invertible `P` and a matrix `Q` with a left inverse `R` such that column `i` of `J * P⁻¹` is `t i`
times column `i` of `Q`. -/
lemma exists_mul_inv_eq_mul_diagonal {O I I' : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (ι : I ↪ I') (J : Matrix I' I O) :
    ∃ (Q : Matrix I' I O) (R : Matrix I I' O) (P : GL I O) (t : I → O),
      R * Q = 1 ∧ J * P⁻¹.val = Q * diagonal t := by
  -- A Hermite form reduces `J` to a square matrix `D`, which has a Smith form.
  obtain ⟨U, -, D, -, hJ : J = U.val.submatrix id ι * D, -⟩ := isValuationPair_top.hermite ι J
  obtain ⟨K, -, P, -, t, rfl : D = K.val * diagonal t * P.val⟩ :=
    isValuationPair_top.smith_normal_form D
  have hU : U⁻¹.val.submatrix ι id * U.val.submatrix id ι = 1 := by
    rw [← submatrix_mul U⁻¹.val U.val ι id ι bijective_id, U.inv_mul, submatrix_one_embedding]
  refine ⟨U.val.submatrix id ι * K.val, K⁻¹.val * U⁻¹.val.submatrix ι id, P, t, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ K.val, hU, Matrix.one_mul, K.inv_mul]
  · simp only [hJ, Matrix.mul_assoc, P.mul_inv, Matrix.mul_one]

/-! ### The two lattices of forms -/

namespace FrobeniusCycle

section Edges
variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-! ### Stability of the two lattices of forms -/

/-! ### One edge -/

/-! ### Duality -/

/-- For a Frobenius cycle `T` over a valuation domain `O` of characteristic zero, a pairing of an
edge with the edge of dual lattices exists if `p = T.p` is not a unit in `O` and the degree `n` in
each letter is less than `q = T.q`, the number of elements of the residue field of `W`. -/
lemma exists_isEdgePairing [IsDomain O] [ValuationRing O] [CharZero O] (hp : ¬IsUnit (T.p : O))
    (hn : n < T.q) : ∃ b b' : Exponents N k n → O, T.IsEdgePairing b b' := by
  -- In one letter, `b₀ γ` is `p ^ (k log_p q)` divided by a multinomial coefficient, and with these
  -- weights the substitutions by a matrix and by its transpose are adjoint.
  obtain ⟨b₀, hb₀_mul, hb₀_adj⟩ :=
    Average.exists_isAdjointWeight (Fin k) T.prime hp (T.frobExp * N)
  -- The factor `u` raises the exponent `k log_p q` to `c₀ = k² log_p q`.
  let u : O := (T.p : O) ^ ((k - 1) * k * (T.frobExp * N))
  refine ⟨fun β ↦ ∏ s, u * b₀ (β s).val, fun β ↦ ∏ s, ((β s).val.multinomial : O),
    fun g α β ↦ ?_, fun β ↦ ?_⟩
  · have h_transpose (s : ZMod N) : T.letterMatrix s (transposeGL g) = (T.letterMatrix s g)ᵀ := by
      -- The simp lemma `coe_units_inv` would hide that the inverse is one in `GL`.
      by_cases h_even : T.isEven s <;>
        simp [letterMatrix_apply, h_even, transposeGL, transpose_map, -coe_units_inv]
    simp only [letterRep_apply, kroneckerPi, of_apply, ← prod_mul_distrib, h_transpose]
    refine prod_congr rfl fun s _ ↦ ?_
    have h_adj : b₀ (β s).val * symPowMatrix n (T.letterMatrix s g)ᵀ (β s) (α s) =
        b₀ (α s).val * symPowMatrix n (T.letterMatrix s g) (α s) (β s) := by
      simpa [symPowMatrix, mul_comm] using
        (hb₀_adj (T.letterMatrix s g) (α s).val (β s).val).symm
    rw [mul_assoc, h_adj, mul_assoc]
  · have h_exponent : (k - 1) * k * (T.frobExp * N) + k * (T.frobExp * N) =
        T.multinomialExponent k := by
      rw [multinomialExponent, ← add_mul, Nat.sub_one_mul, Nat.sub_add_cancel k.le_mul_self, sq]
    have h_letter (s : ZMod N) :
        u * b₀ (β s).val * (β s).val.multinomial = (T.p : O) ^ T.multinomialExponent k := by
      rw [mul_assoc, mul_comm (b₀ _), ← hb₀_mul _ (by rwa [Monomials.degree_eq, pow_mul]),
        Fintype.card_fin, ← pow_add, h_exponent]
    simp only [← prod_mul_distrib, h_letter, prod_const, card_univ, ZMod.card, ← pow_mul,
      mul_comm N]

/-! ### Functions on edges -/

section Global

variable {X E : Type*} [Fintype X] [DecidableEq X]

/-- The integral functions on origins have small colength in the functions on edges that depend only
on the origin. Here `O` is a valuation domain and `T` is a Frobenius cycle from the local ring `W`
to `O`. `w = T.sqrtPrime` squares to the prime `T.p`. The edge `e : E` has the origin `src e : X`
and a change of basis `g e ∈ GL_k(W)`. The matrix `T.edgeRestriction n r src g` sends a function `φ`
on origins to `e ↦ Δ ρ(g e) φ(src e)`. Here `ρ = T.letterRep n`, and `Δ` multiplies the coefficient
at `β` by `w ^ depth β`. `T.originFunctions n r src g` consists of the `ψ` with some `w ^ m • ψ` in
the image of this matrix.

Suppose that every edge from every origin occurs. That is, each pair of a point of `X` and a left
coset in `ParahoricCosets W k r` is `(src e, (g e)⁻¹)` for some `e`. Suppose also that all depths
are at most `x`. Then there are matrices `Q` and `R` with `R * Q = 1`, such that `Q *ᵥ φ` lies in
`originFunctions` for every `φ`. Moreover `Q * d = edgeRestriction` for a `d` whose determinant
divides `w ^ l`. Here `l` is `|X|` times the sum over `1 ≤ δ ≤ x` of the dimensions of the spaces
`deepForms`. These are the forms over the residue field of `O` all of whose translates have only
monomials of depth at least `δ`. -/
lemma exists_originFunctions_factorization_det_dvd [Fintype E] [DecidableEq E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [ValuationRing O]
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {x : ℕ} (h_depth : ∀ β : Exponents N k n, T.depth k n r β ≤ x) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      (∀ φ : X × Exponents N k n → O, Q *ᵥ φ ∈ T.originFunctions n r src g) ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ∑ δ ∈ range x,
        finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1))) := by
  classical
  -- Elementary divisors: `J * P⁻¹ = Q * diagonal t` for the inclusion `J`.
  set J : Matrix (E × Exponents N k n) (X × Exponents N k n) O := T.edgeRestriction n r src g
  let ι : X × Exponents N k n ↪ E × Exponents N k n :=
    .ofSurjective _ ((Prod.fst_surjective.comp h_surj).prodMap surjective_id)
  obtain ⟨Q, R, P, t, hRQ : R * Q = 1, hJP : J * P⁻¹.val = Q * diagonal t⟩ :=
    exists_mul_inv_eq_mul_diagonal ι J
  -- So `t i` divides the normalized coefficients of all translates of column `i` of `P⁻¹`.
  have ht_dvd (i : X × Exponents N k n) (y : X) (γ : GL (Fin k) W) (β : Exponents N k n) :
      t i ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n γ *ᵥ fun α ↦ P⁻¹.val (y, α) i) β := by
    rw [← depthScaling_mulVec_apply]
    refine T.dvd_depthScaling_mulVec_of_dvd_edgeRestriction (φ := P⁻¹.val.col i) h_surj
      (fun e ↦ ?_) y γ β
    change t i ∣ (J * P⁻¹.val) e i
    simp [hJP, -coe_units_inv]
  -- With `γ = 1`, it divides `w ^ x` times a column of an invertible matrix, hence `w ^ x`.
  have ht_pow (i : X × Exponents N k n) : t i ∣ T.sqrtPrime ^ x := by
    refine dvd_of_forall_dvd_mul_inv_apply P (i := i) fun ⟨y, β⟩ ↦ ?_
    have h_mul : t i ∣ T.sqrtPrime ^ T.depth k n r β * P⁻¹.val (y, β) i := by
      simpa using ht_dvd i y 1 β
    exact h_mul.trans (mul_dvd_mul_right (pow_dvd_pow T.sqrtPrime (h_depth β)) _)
  refine ⟨Q, R, diagonal t * P.val, fun φ ↦ ?_, hRQ, ?_, ?_⟩
  · -- With `w ^ x = t i * t' i`, the vector `w ^ x • Q φ` is a value of `J`.
    choose t' ht' using (ht_pow : ∀ i : X × Exponents N k n, ∃ c : O, T.sqrtPrime ^ x = t i * c)
    have h_scalar : diagonal t *ᵥ diagonal t' *ᵥ φ = T.sqrtPrime ^ x • φ :=
      funext fun i ↦ by simp [mulVec_diagonal, ← mul_assoc, ← ht']
    exact ⟨x, P⁻¹.val *ᵥ diagonal t' *ᵥ φ,
      by rw [mulVec_mulVec, hJP, ← mulVec_mulVec, h_scalar, mulVec_smul]⟩
  · rw [← Matrix.mul_assoc, ← hJP, Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
  -- If `t j` does not divide `w ^ δ`, column `j` has only depths above `δ` modulo `𝔪_O`.
  have h_deep (δ : ℕ) (j : X × Exponents N k n) (hj : ¬t j ∣ T.sqrtPrime ^ δ) (y : X) :
      (fun α ↦ P⁻¹.val (y, α) j) ∈
        T.translatesIn n 0 (maximalIdeal O) {β | T.depth k n r β < δ + 1} := by
    intro γ _ β hβ
    refine (mem_maximalIdeal _).2 fun h_unit ↦ hj ?_
    exact (h_unit.dvd_mul_right.1 (ht_dvd j y γ β)).trans
      (pow_dvd_pow T.sqrtPrime (Nat.le_of_lt_succ hβ))
  -- The columns of `P⁻¹` are independent modulo `𝔪_O`, which bounds the number of these `j`.
  have h_card (δ : ℕ) : #{i : X × Exponents N k n | ¬t i ∣ T.sqrtPrime ^ δ} ≤ Fintype.card X *
      finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)) :=
    card_le_mul_finrank_of_dual_rows P⁻¹.val P.val (fun j _ i ↦ by rw [P.mul_inv, one_apply])
      fun j hj y ↦ T.residue_mem_translatesIn (h_deep δ j (mem_filter.1 hj).2 y)
  rw [det_mul, det_diagonal, (isUnits_det_units P).mul_right_dvd, mul_sum]
  exact (prod_dvd_pow_sum_card ht_pow).trans
    (pow_dvd_pow T.sqrtPrime (sum_le_sum fun δ _ ↦ h_card δ))

end Global

end Edges

/-! ### Large defect -/

end FrobeniusCycle

end New

end
end GRHReadable
end


