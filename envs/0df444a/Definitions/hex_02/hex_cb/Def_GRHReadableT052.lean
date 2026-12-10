-- Prove2me | Definitions.hex_02.hex_cb.Def_GRHReadableT052
-- name    : GRHReadableT052
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:20:22.121005+00:00
-- url     : https://prove2.me/theorems/02cbda85-790b-5e0f-b978-3409532aafa1
-- title:
--   Definitions bundle GRHReadableT052 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 192 declarations of that development: 18 definitions, 3 inductive types or structures, 1 instance and 170 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.AreOppositeNodes`, `GRHReadable.New.DiscreteSeries.AreSeparatedNodes`, `GRHReadable.New.DiscreteSeries.alternatingSignForm`, `GRHReadable.New.DiscreteSeries.isometryScale`, `GRHReadable.New.DiscreteSeries.polyVec`, `GRHReadable.New.DiscreteSeries.positionIsometry`, `GRHReadable.New.DiscreteSeries.positionVec`, `GRHReadable.New.Exchange.IntegralFrame.stdDatum`, `GRHReadable.New.Filling.besselCharMatrix`, `GRHReadable.New.Floors.Place.FourierSqNormLe`, `GRHReadable.New.Floors.Place.IsSolvedIn`, `GRHReadable.New.Floors.Place.blockChart`, `GRHReadable.New.Floors.Size.AgreesModulo`, `GRHReadable.New.Floors.Size.GaugesDifferLe`, `GRHReadable.New.Floors.Size.HasShortDual`, `GRHReadable.New.Floors.Size.InducedLengthLe`, `GRHReadable.New.Floors.Size.IsBalanced`, `GRHReadable.New.Floors.Size.LengthLeAt`, `GRHReadable.New.FullOrCut.select`, `GRHReadable.New.IsPosFirstOrder`, `GRHReadable.New.convolve`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bessel.SchurBound`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.Bruhat.FourierKernels`, `Lib.DiscreteSeries.Bruhat.QuadricBlocks`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, `Lib.General.Algebra.ResidueSums`, `Lib.General.LinearAlgebra.MatricesNearIdentity`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.TameGaussSum`, `New.Appendix.DiscreteSeries.StationaryPosition`, `New.Spanning.Bessel.Basic`, `New.Spanning.Frames.Lengths`, `New.Spanning.Frames.TwoGauges`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT036` and `GRHReadableT037` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT066` and `GRHReadableT067`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_8a.hex_df.Def_GRHReadableT036
import Definitions.hex_cf.hex_28.Def_GRHReadableT037

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

namespace Space

/-- The image in the adelic group of any subgroup of the rational points is discrete. -/
instance instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed {S : Subgroup (U V.J)} : DiscreteTopology (Subgroup.map V.ratEmbed S) :=
  .of_subset V.discreteTopology_Gamma (S.map_le_range V.ratEmbed)

end Space

end New

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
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

namespace New

/-!
## Reduction at places, principal levels and levels defined by reductions

`star w` is the complex conjugate place; `New.ofSplitPlace` puts a matrix of GL_n(E_w) into G_f at a
place w ≠ `star w`, with component 1 away from w and `star w`.
-/

/-! ### Levels cut out by reductions at a family of places -/

section LevelsAtPlaces

open _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] {a : 𝓞 E}
  [IsCMField E]
variable {w : ι → FinPlace E} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))}

/-- For finitely many distinct places w_i, none conjugate to a w_j, the index of the level
`New.levelOf` w H in K₀ is the index of H in ∏ GL_n(k_{w_i}). -/
lemma relIndex_levelOf [Finite ι] [h : IsConjApart w] :
    (levelOf w H).relIndex (stdLevel E n) = H.index := by
  -- The level is the preimage of `H` under the surjection `reduceFamily w`.
  have h_surj : Surjective (reduceFamily (n := n) w) :=
    fun s ↦ (exists_reduceFamily_eq s).imp fun _ hk ↦ hk.2
  simp [levelOf, relIndex, subgroupOf, comap_map_eq_self, H.index_comap_of_surjective h_surj]

end LevelsAtPlaces

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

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
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-- For `s` in the step `𝒩_l = floorUnipotent l` and `a ≠ l`, the entry of `s` just above the
diagonal at the frame vectors `(a, a + 1)` vanishes. -/
lemma floorUnipotent_superdiag_eq_zero (a : Fin 𝔰.ϱ) (hs : s ∈ floorUnipotent l) (hl : l ≠ a) :
    s.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) = 0 := by
  obtain ⟨h_floor, h_unipotent⟩ := mem_inf.1 hs
  rw [← one_apply_ne (α := A) (besselFrame_injective.ne a.castSucc_lt_succ.ne)]
  obtain h_lt | h_gt := hl.symm.lt_or_gt
  · -- The row `a` has floor below `l`.
    exact apply_eq_one_apply_of_mem_floorGroup h_floor _ _
      (.inl (by simp [h_lt]))
  · -- Both indices are given the middle level `ϱ`.
    exact mem_unipotentBelow.1 h_unipotent _ _ (by grind)

/-! ### Conjugation and projections -/

/-- The fixer `H_{l+1}` of the floors up to `l` normalises the step `𝒩_l = H_l ∩ 𝒩_{<l+1}`. -/
lemma conj_mem_floorUnipotent (hg : g ∈ floorUnipotent l) (σ : T.G)
    (hσ : σ ∈ floorGroup (l + 1)) : σ * g * σ⁻¹ ∈ floorUnipotent l := by
  obtain ⟨hg_floor, hg_unipotent⟩ := mem_inf.1 hg
  have hσ_floor : σ ∈ floorGroup l := floorGroup_anti l.le_succ hσ
  exact mem_inf.2 ⟨mul_mem (mul_mem hσ_floor hg_floor) (inv_mem hσ_floor),
    conj_mem_unipotentBelow hσ hg_unipotent⟩

/-- Conjugation by the fixer `H_{l+1}` of the floors up to `l` keeps the entry at the frame vectors
`(f_a, f_{a+1})` of an element of the unitriangular group `𝒩_{<l}` of the floors below `l`. -/
lemma superdiag_conj_eq (hg : g ∈ unipotentBelow l) (hs : s ∈ floorGroup (l + 1)) :
    (s * g * s⁻¹).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
      g.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) := by
  by_cases ha : a < l
  · -- The row `a` of `s` and the column `a + 1` of `s⁻¹`, in the frame, are those of `1`.
    have h_row (k : 𝔰.BesselIndex) : s.val (𝔰.besselFrame a.castSucc) k =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (𝔰.besselFrame a.castSucc) k :=
      apply_eq_one_apply_of_mem_floorGroup hs _ k (.inl (by simp [ha.le]))
    have h_col (k : 𝔰.BesselIndex) : s⁻¹.val k (𝔰.besselFrame a.succ) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) k (𝔰.besselFrame a.succ) :=
      apply_eq_one_apply_of_mem_floorGroup (inv_mem hs) k _
        (.inr (by simp [floorOf_besselFrame, ha]))
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, h_row, h_col]
    simp [Matrix.one_apply]
  · -- Both matrices lie in `unipotentBelow l`, where this entry vanishes.
    grind [conj_mem_unipotentBelow (floorGroup_anti l.le_succ hs) hg]

/-! ### Leading minors of the products of the frame vectors -/

/-! ### Action on coordinates of vectors -/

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

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

/-- For `u` in `𝖴` and `h` in `H`, each entry of `h` is the entry at the same place of `u * h` or
of `1`. -/
lemma besselH_apply_eq_or (hu : u ∈ besselU) (hh : h ∈ besselH) (i j : 𝔰.BesselIndex) :
    h.val i j = (u * h).val i j ∨ h.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j := by
  revert i j
  simp [apply_eq_one_apply_of_mem_floorGroup hh, apply_inr_of_mem_besselU hu, Matrix.mul_apply]

/-- Let `u` be block unitriangular (`besselU`) and let `h` fix the basis vectors outside `κ`
(`besselH`). If `u * h` is integral over `Q` and congruent to `1` modulo `g` (`New.unitaryLevel`),
then so is `h`. -/
lemma mem_unitaryLevel_of_besselU_mul (hu : u ∈ besselU) (hh : h ∈ besselH)
    (h_level : u * h ∈ unitaryLevel Q g T.splitGram) :
    h ∈ unitaryLevel Q g T.splitGram := by
  -- Apply `besselH_apply_eq_or` to `h`, and to `h⁻¹`: the inverse `(u * h)⁻¹` is `h⁻¹` multiplied
  -- on the left by the unipotent `h⁻¹ * u⁻¹ * h`.
  have h_normalizer : h⁻¹ ∈ normalizer T.besselU :=
    besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup (inv_mem hh))
  have h_conj : h⁻¹ * u⁻¹ * h ∈ besselU := by
    simpa using (mem_normalizer_iff.1 h_normalizer u⁻¹).1 (inv_mem hu)
  have h_inv : (u * h)⁻¹ = h⁻¹ * u⁻¹ * h * h⁻¹ := by group
  have h_inv_entry (i j : 𝔰.BesselIndex) : h⁻¹.val i j = (u * h)⁻¹.val i j ∨
      h⁻¹.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j := by
    rw [h_inv]
    exact besselH_apply_eq_or h_conj (inv_mem hh) i j
  have h_one (i j : 𝔰.BesselIndex) : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j ∈ Q := by
    simp [Matrix.one_apply, apply_ite (· ∈ Q)]
  obtain ⟨h_intGL, h_congr⟩ := mem_unitaryLevel_splitGram_iff.1 h_level
  obtain ⟨h_int, h_inv_int⟩ : (∀ i j : 𝔰.BesselIndex, (u * h).val i j ∈ Q) ∧
      ∀ i j : 𝔰.BesselIndex, (u * h)⁻¹.val i j ∈ Q := mem_intGL.1 h_intGL
  -- So integrality and the congruence modulo `g` pass from `u * h` to `h`, entry by entry.
  refine mem_unitaryLevel_splitGram_iff.2 ⟨mem_intGL.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · obtain h_eq | h_eq := besselH_apply_eq_or hu hh i j <;> rw [h_eq]
    exacts [h_int i j, h_one i j]
  · rw [← Subgroup.coe_inv]
    obtain h_eq | h_eq := h_inv_entry i j <;> rw [h_eq]
    exacts [h_inv_int i j, h_one i j]
  · rw [Matrix.smul_apply, Matrix.sub_apply]
    obtain h_eq | h_eq := besselH_apply_eq_or hu hh i j <;> rw [h_eq]
    · exact h_congr i j
    · simp

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place

Algebra and measure theory on the unitary group `G` of the form `New.Shape.Form.splitGram T`, first
over a ring with involution and a `τ` of trace one, then over a place `A` (`New.Floors.Place`),
along its floors. The basis is `e_a`, a middle block, `e*_a` (`a < ϱ`). `V_l` is spanned by the
basis vectors of floor at least `l`: for `l ≤ ϱ`, the middle block and the pairs with `l ≤ a`. `h`
is the form. The frame `f_0, …, f_ϱ` (`New.Shape.besselFrame`) is `e_0, …, e_(ϱ-1)` followed by
the last vector `z` of the middle block.

In `New.Floors.FloorGroups`, the groups `floorGroup`, `unipotentBelow`, `floorUnipotent` and
`partialUnitriangularGroup` are `G_l = U(V_l)`, `N_(<l)`, `N_l = G_l ∩ N_(<l+1)` and `Q_l`. The
group `Q_l` consists of the elements unitriangular on the first `l` frame vectors, for `l ≤ ϱ + 1`.

`∗ₘ` is convolution of measures, so `μ ∗ₘ dirac s` is the right translate of `μ` by `s`.

* `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`:
  `N_a` is a Heisenberg group, given by Eichler maps.
* `New.Floors.FloorGroups.bijOn_mulVec_eStar`: `u ↦ u e*_a` maps `N_a` bijectively onto the
  isotropic vectors `y` of `V_a` with `h(e_a, y) = 1`.
* `New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`: an element of `N_(<ϱ)` is a product in
  `N_0 ⋯ N_(ϱ-1)` with unique factors.
* `New.Floors.Place.heisenbergMeasure`, `New.Floors.ascConv`: invariant measures on `N_l` and, by
  convolution, on `N_(<j)`.
* `New.Floors.HyperbolicBasis`, `New.Floors.HyperbolicBasis.floorQuadricMeasure`: hyperbolic bases
  of `V_ϱ` and `V_b`, and measures on quadrics in `V_b`, which disintegrate the Haar measure
  (`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`).
* `New.Floors.Place.plancherel_inequality`: Plancherel's inequality on `A ^ ι`.

Notions from other files:
* `New.SplitIndex`: The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a
  disjoint union.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Floors.FloorGroups.floorOf`: The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for
  `z`, `ϱ + 1` for the other middle indices.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.GRHReadable.Function _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

/-! ### The Heisenberg groups of the floors and the Bessel subgroup -/

variable {a p q}

attribute [local simp ↓] _root_.GRHReadable.New.Floors.FloorGroups.heisenbergElem_mulVec
/-- Let `s` lie in `G_{a+1}` (`floorGroup (a + 1)`), the group fixing the basis vectors of floor at
most a. Let ν(v, β) = `heisenbergElem a (v, β)` be the Heisenberg isometry of floor a, where v is a
vector on the floors at least a + 1 and β is skew-adjoint. Then s ν(v, β) = ν(sv, β) s, where sv is
the block of s on the floors at least a + 1 applied to v. -/
lemma mul_heisenbergElem (h : s ∈ floorGroup (a + 1)) :
    s * heisenbergElem a p =
      heisenbergElem a (s.val.val.toSquareBlockProp (a + 1 ≤ floorOf ·) *ᵥ p.1, p.2) * s := by
  -- `s` fixes `e_a`, keeps the form and acts on `V_(a+1)` by its block
  set v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ p.1 with hv
  have h_block :
      inclMatrix A (↑) *ᵥ s.val.val.toSquareBlockProp (a + 1 ≤ floorOf ·) *ᵥ p.1 = s.val.val *ᵥ v :=
    inclMatrix_mulVec_floor_block a.2 h p.1
  have h_fix : s.val.val *ᵥ Pi.single (inl a) (1 : A) = Pi.single (inl a) 1 := by
    have h_point : orbitPoint a.castSucc s = Pi.single (𝔰.besselFrame a.castSucc) 1 :=
      (mem_partialUnitriangularGroup_succ_iff (by grind)).1
        (mem_partialUnitriangularGroup_of_mem_floorGroup h)
    simpa using orbitPoint_eq_iff.1 h_point
  have h_coord (w : 𝔰.BesselIndex → A) : (s.val.val *ᵥ w) (eStar a) = w (eStar a) := by
    simpa [h_fix, -mulVec_mulVec] using form_mulVec_mulVec s (Pi.single (inl a) 1) w
  ext : 2
  refine ext_iff_mulVec.2 fun w ↦ ?_
  simp [h_block, ← hv, ← mulVec_mulVec, mulVec_add, mulVec_smul, h_fix, h_coord, form_mulVec_mulVec]

/-- The Heisenberg group law: ν(v, β)ν(v', β') = ν(v + v', β + β' + (x − x̄)), where x = τh(v', v).
Here v and v' are vectors of the floors at least a + 1, extended by zero, β and β' are skew, h is
the form of the Gram matrix, and τ is the given element with τ + τ̄ = 1.

A special case of the composition law of Eichler–Siegel transformations on the unipotent radical of
an isotropic line's stabiliser, in matrix coordinates for one floor. -/
lemma heisenbergElem_mul :
    (heisenbergElem a p * heisenbergElem a q : T.G) =
      heisenbergElem a
        (p.1 + q.1,
          p.2 + q.2 +
            skewPart
              (element * star (inclMatrix A (↑) *ᵥ q.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ
                p.1)) := by
  set v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ p.1 with hv
  set v' : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ q.1 with hv'
  -- apply both sides to a vector; the vectors `v`, `v'` and `e_a` have coordinate `0` at `e*_a`
  have hv_coord : v (eStar a) = 0 := by simp [v, inclMatrix_val_mulVec]
  have hv'_coord : v' (eStar a) = 0 := by simp [v', inclMatrix_val_mulVec]
  have h_orth : star v ⬝ᵥ T.splitGram *ᵥ Pi.single (inl a) 1 = 0 := by
    simp [v, inclMatrix_val_mulVec]
  have h_star : star (star v' ⬝ᵥ T.splitGram *ᵥ v) = star v ⬝ᵥ T.splitGram *ᵥ v' :=
    star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq v' v
  ext : 2
  refine ext_iff_mulVec.2 fun w ↦ ?_
  simp [← hv, ← hv', ← mulVec_mulVec, mulVec_add, mulVec_smul, hv_coord, hv'_coord, h_star]
  rw [eq_sub_of_add_eq' (element_add_star (A := A))]
  module

/-- Let `A` have a trace-one element τ (τ + τ̄ = 1) and let `T.splitGram` be hermitian and
invertible, with h(v, w) = v* · `T.splitGram` · w. For a < ϱ, a vector v on the indices of floor at
least a + 1 (extended by zero) and a skew-adjoint β, the inverse of the Heisenberg element ν(v, β)
of floor a is ν(−v, x − x̄ − β), where x = τh(v, v). -/
lemma heisenbergElem_inv :
    (heisenbergElem (T := T) a p)⁻¹ =
      heisenbergElem a
        (-p.1,
          skewPart
            (element *
              star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1) - p.2) := by
  refine inv_eq_of_mul_eq_one_right (heisenbergElem_mul.trans ?_)
  ext : 2
  -- the vectors cancel and so do the two corrections `x − x̄`
  simp [heisenbergElem, eichlerMap, mulVec_neg]

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m}
  (b : Fin 𝔰.n)
  [MeasurableSpace Z]
  {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- An element `s` of `G_l` acts on the coordinates of floor at least `l` by a block that preserves
their volume. -/
lemma measurePreserving_floor_block_mulVec [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup l) :
    MeasurePreserving fun v : { a // l ≤ floorOf a } → A ↦
      (s : GL 𝔰.BesselIndex A).val.toSquareBlockProp (l ≤ floorOf ·) *ᵥ v := by
  -- `s` is block triangular with the identity on the indices of floor below `l`, so the block has
  -- the determinant of `s`, which has norm one
  have outside : s.val.val.toSquareBlockProp (¬l ≤ floorOf ·) = 1 := by
    ext i j
    have h_entry : s.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
      h i j (by grind)
    simpa [toSquareBlockProp_def, one_apply, Subtype.ext_iff] using h_entry
  have h_det : s.val.val.det = (s.val.val.toSquareBlockProp (l ≤ floorOf ·)).det := by
    simp [twoBlockTriangular_det' s.val.val (l ≤ floorOf ·) (by grind [one_apply_ne]), outside]
  have h_unitary : s.val.val.det ∈ unitary A := (U.det (H.2.map detMonoidHom) s).property
  refine measurePreserving_mulVec _ ?_
  rw [← h_det]
  exact h_unitary.1

/-- Let `η_l = heisenbergMeasure l` be the measure on the unitary group `T.G` carried by the
Heisenberg group `N_l`. For `l < ϱ` it is the image of Haar measure on `V_(l+1)` times the skew
measure of the place under `heisenbergElem`, and otherwise it is the unit mass at `1`. If `s` lies
in `G_(l+1) = floorGroup (l + 1)`, the unitary elements fixing every basis vector of floor below
`l + 1`, then `dirac s ∗ₘ η_l = η_l ∗ₘ dirac s`. -/
lemma dirac_mconv_heisenbergMeasure_comm [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup (l + 1)) :
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l ∗ₘ dirac s := by
  fun_cases heisenbergMeasure
  case case2 => simp
  case case1 hl =>
    -- by `mul_heisenbergElem`, moving `s` across applies its block to the vector, which keeps the
    -- volume
    nth_rw 2 [← ((measurePreserving_floor_block_mulVec h).prod (.id _)).map_eq]
    simp (disch := fun_prop) [↓Measure.map_map, mul_heisenbergElem (a := ⟨l, hl⟩) h, Prod.map_def,
      ↓ dirac_mconv, ↓ comp_def, ↓ mconv_dirac]

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

variable {σ}

lemma lintegral_mconv_dirac (f : T.G → ℝ≥0∞) :
    lintegral (μ ∗ₘ dirac s) f = ∫⁻ x : T.G, f (x * s) ∂μ := by
  simpa [↓ mconv_dirac] using lintegral_map_equiv f (.mulRight s)

lemma lintegral_dirac_mconv (f : T.G → ℝ≥0∞) (s : T.G) :
    lintegral (dirac s ∗ₘ μ) f = ∫⁻ x : T.G, f (s * x) ∂μ := by
  simpa [↓ dirac_mconv] using lintegral_map_equiv f (.mulLeft s)

/-- If `dirac s ∗ₘ μ = μ ∗ₘ dirac t`, then the substitution `x ↦ s⁻¹ * x * t` preserves integrals
against `μ`. -/
lemma lintegral_eq_of_dirac_mconv_eq {t : T.G} (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) :
    lintegral μ f = ∫⁻ x : T.G, f (s⁻¹ * x * t) ∂μ := by
  simpa [↓lintegral_dirac_mconv, ↓lintegral_mconv_dirac, mul_assoc] using
    congrArg (lintegral · fun x : T.G ↦ f (s⁻¹ * x)) h

/-- The integral against a convolution as an iterated integral, with the right factor outside. -/
lemma lintegral_mconv_symm (hf : Measurable f) :
    lintegral (μ ∗ₘ ν) f = ∫⁻ y : T.G, ∫⁻ x : T.G, f (x * y) ∂μ ∂ν :=
  (lintegral_mconv hf).trans (lintegral_lintegral_swap (by fun_prop))

/-- The mass of `Y` under `μ ∗ₘ ν` is the `ν`-integral of the mass of `Y * y⁻¹` under `μ`. -/
lemma mconv_apply_eq_lintegral {Y : Set T.G} (hY : MeasurableSet Y) :
    (μ ∗ₘ ν) Y = ∫⁻ y : T.G, μ {x : T.G | x * y ∈ Y} ∂ν :=
  (map_apply measurable_mul hY).trans (prod_apply_symm (measurable_mul hY))

/-- If `dirac s` commutes with `ν` for `μ`-almost every `s`, then `μ` commutes with `ν` under
convolution. -/
lemma mconv_comm_of_ae (h : ∀ᵐ s : T.G ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  calc lintegral (μ ∗ₘ ν) f = ∫⁻ s, ∫⁻ y, f (s * y) ∂ν ∂μ := lintegral_mconv hf
    _ = ∫⁻ s, ∫⁻ y, f (y * s) ∂ν ∂μ :=
      lintegral_congr_of_ae_imp h fun s hs ↦ by
        rw [← lintegral_dirac_mconv, hs, lintegral_mconv_dirac]
    _ = lintegral (ν ∗ₘ μ) f := (lintegral_mconv_symm hf).symm

omit [TopologicalSpace A] [Place A] [SFinite μ] in
/-- A function with nonzero integral is nonzero at some point where a given almost everywhere
property holds. -/
lemma exists_ne_zero_of_ae {p : T.G → Prop} (h : ∀ᵐ x : T.G ∂μ, p x) (hf : lintegral μ f ≠ 0) :
    ∃ x : T.G, p x ∧ f x ≠ 0 := by
  by_contra! h_zero
  exact hf (lintegral_eq_zero_of_ae_eq_zero (h.mono h_zero))

variable [H : IsHermitianUnit T.splitGram]

/-- Plancherel's inequality with a damping factor `∏ i, G (v i)`, for `G ≥ 0` continuous and
integrable and the additive character `ψ` of the place `A`: the constant is the `L¹` norm of the
transform of `G` (dilated by `ξ`), to the power `card ι`. -/
lemma Place.lintegral_damped_fourier_le (ξ : A) {G : A → ℝ} (hG : Continuous G)
    (hG_int : Integrable G) (hG_pos : 0 ≤ G) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖(‖∫ w : ι → A, P.ψ (ξ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i : ι, G (v i) : ℂ)‖ₑ ≤
      (∫⁻ a : A, ‖∫ v : A, G v * P.ψ (star v * ξ * a)‖ₑ) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
  -- Expand the square as a double integral over `x = (w, w')` and integrate over `v` first.
  let g (v : ι → A) (x : (ι → A) × (ι → A)) : ℂ :=
    P.ψ (ξ * star v ⬝ᵥ (x.2 - x.1)) * ((∏ i, G (v i)) * (star (f x.1) * f x.2))
  have hg : Integrable g.uncurry :=
    .mono ((Integrable.fintype_prod fun _ ↦ hG_int).smul_prod (hf.mul_prod hf))
      (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [g, uncurry])
  have h_expand (v : ι → A) :
      ‖∫ w : ι → A, P.ψ (ξ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i : ι, (G (v i) : ℂ) =
        ∫ x : (ι → A) × (ι → A), g v x := by
    rw [← Complex.conj_mul', ← integral_conj, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [g, mul_sub, P.ψ.map_sub_eq_div, division_def, Complex.inv_eq_conj]
    ring
  -- The transform of the damping factor is a product of transforms of `G`.
  have h_factor (z : ι → A) : ‖∫ v : ι → A, P.ψ (ξ * star v ⬝ᵥ z) * ∏ i : ι, (G (v i) : ℂ)‖ₑ ≤
      ∏ i : ι, ‖∫ v : A, G v * P.ψ (star v * ξ * z i)‖ₑ := by
    have ψ_sum (s : Finset ι) (x : ι → A) : P.ψ (∑ i ∈ s, x i) = ∏ i ∈ s, P.ψ (x i) := by
      induction s using Finset.cons_induction <;> simp [*, AddChar.map_add_eq_mul]
    simp [enorm, ← ofNNReal_finsetProd, ← nnnorm_prod, ← integral_fintype_prod_volume_eq_prod,
      dotProduct, Finset.mul_sum, Finset.prod_mul_distrib, mul_comm, mul_left_comm, ψ_sum]
  -- For a fixed difference `z = w' - w`, Cauchy–Schwarz bounds `∫ |f w| |f (w + z)|`.
  have h_cauchy (z : ι → A) :
      ∫⁻ w : ι → A, ‖f w‖ₑ * ‖f (w + z)‖ₑ ≤ ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    simpa [← rpow_add_of_nonneg, ← two_mul, lintegral_add_right_eq_self (‖f ·‖ₑ ^ 2)] using
      lintegral_mul_le_Lp_mul_Lq _ .two_two hf.1.enorm (hf.comp_add_right z).1.enorm
  have h_diff (z : ι → A) : ∫⁻ w : ι → A, ‖∫ v : ι → A, g v (w, w + z)‖ₑ ≤
      (∏ i : ι, ‖∫ v : A, G v * P.ψ (star v * ξ * z i)‖ₑ) * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    simpa [g, ← mul_assoc (ψ _), integral_mul_const, lintegral_const_mul'] using
      mul_le_mul' (h_factor z) (h_cauchy z)
  have h_nonneg (v : ι → A) :
      (‖∫ x : (ι → A) × (ι → A), g v x‖ : ℂ) = ∫ x : (ι → A) × (ι → A), g v x := by
    simp [← h_expand, abs_of_nonneg (hG_pos _)]
  simp only [Complex.ofReal_prod, h_expand]
  calc ∫⁻ v, ‖∫ x, g v x‖ₑ
    _ ≤ ‖∫ v, ∫ x, g v x‖ₑ := by
      -- The inner integrals are non-negative reals.
      grw [← ofReal_integral_norm_eq_lintegral_enorm (by exact hg.integral_prod_left),
        Real.ofReal_le_enorm]
      rw [← integral_congr_ae (.of_forall h_nonneg), integral_complex_ofReal]
      simp [enorm]
    _ ≤ ∫⁻ x : (ι → A) × (ι → A), ‖∫ v, g v x‖ₑ := by
      grw [integral_integral_swap hg, enorm_integral_le_lintegral_enorm]
    _ ≤ ∫⁻ z : ι → A, ∫⁻ w, ‖∫ v, g v (w, w + z)‖ₑ := by
      grw [volume_eq_prod, ← (measurePreserving_prod_add_swap ..).map_eq, lintegral_map_le,
        lintegral_prod_le]
    _ ≤ ∫⁻ z : ι → A, (∏ i, ‖∫ v, G v * P.ψ (star v * ξ * z i)‖ₑ) * ∫⁻ w, ‖f w‖ₑ ^ 2 :=
      lintegral_mono h_diff
    _ = (∫⁻ a : A, ‖∫ v : A, G v * P.ψ (star v * ξ * a)‖ₑ) ^ card ι *
          ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
      rw [lintegral_mul_const _ (by fun_prop), card, ← Finset.prod_const (lintegral ..),
        ← lintegral_pi_prod _ (by fun_prop), volume_pi]
/-- Plancherel's inequality at a place A: for a unit η and f measurable and integrable on A^ι,
∫ |∫ ψ(η v*w) f(w) dw|² dv ≤ (c/md η)^{|ι|} ∫ |f|². Here v*w is `star v ⬝ᵥ w`, ψ is the additive
character of the place, and md is its `modulus`. The constant c = `kernelBound` is part of the data
of the place: a bound in [0, ∞] on the L¹ norm of the Fourier transform of a kernel that the place
provides. -/
lemma Place.plancherel_inequality (η : Aˣ) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖∫ w : ι → A, P.ψ (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2 ≤
      (P.kernelBound / P.modulus η) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
  -- Damp the integrand by `∏ i, G (star x * v i)`, which tends to `1` as `x → 0`. By Fatou's lemma
  -- it suffices to bound the damped integral for units `x`, which accumulate at `0`.
  obtain ⟨G, hG, hG_int, hG_pos, hG_zero, hG_mass⟩ := P.exists_plancherel_kernel
  let damped (x : A) (v : ι → A) : ℝ≥0∞ :=
    ‖(‖∫ w, P.ψ (η * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i, G (star x * v i) : ℂ)‖ₑ
  have h_limit (v : ι → A) :
      Tendsto (damped · v) (nhds 0) (nhds (‖∫ w, P.ψ (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2)) :=
    Continuous.tendsto' (by fun_prop) 0 _ (by simp [damped, enorm, hG_zero])
  have h_unit (u : Aˣ) : ∫⁻ v : ι → A, damped u v ≤
      (P.kernelBound / P.modulus η) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    -- Substitute `v ↦ (star u)⁻¹ • v` on the left and `z ↦ η * u⁻¹ * z` in the mass of the kernel;
    -- both sides acquire the factor `(modulus u)⁻¹ ^ card ι`.
    grw [lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (star u⁻¹.1 • 1) _), lintegral_map_le,
        ← hG_mass,
        lintegral_eq_mul_lintegral_map (map_mul_volume (η * u⁻¹)) (modulus_ne_zero _)
          (modulus_ne_top _),
        lintegral_map]
    · have h_cancel (a : A) : star u.1 * (star u⁻¹.1 * a) = a := by simp [← mul_assoc, ← star_mul]
      simpa [damped, smul_mulVec, mul_pow, ENNReal.mul_div_right_comm, ENNReal.div_self,
        mul_assoc, h_cancel] using
        mul_le_mul_right (lintegral_damped_fourier_le (η.1 * u⁻¹.1) hG hG_int hG_pos hf hf_meas)
          ((P.modulus u)⁻¹ ^ card ι)
    -- the side goals: measurability, and the determinant is a unit
    any_goals fun_prop
    all_goals simp [IsUnit.pow]
  grw [lintegral_mono fun v ↦ (h_limit v).liminf_eq.ge, lintegral_liminf_le (by fun_prop)]
  exact liminf_le_of_frequently_le'
    ((mem_closure_iff_frequently.1 (dense_of_ae ae_isUnit 0)).mono (Set.forall_mem_range.2 h_unit))

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real unitary group G₁, unipotent coordinates and Bessel functions

The form `(𝔰.middleGram N).splitGram` on the space Y₀ of column vectors indexed by `𝔰.BesselIndex`
is the sum of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Its
archimedean version is the complex form `New.Shape.J₁`, whose space has basis `e_a`, `x_i`, `z`,
`e*_a` with `h(z, z) = -1` for the hermitian form `h`, and frame `e_0, …, e_{ϱ-1}, z`. The file
embeds the unitary group of X₀ in U(Y₀) and in `G₁`. It gives explicit elements of the unipotent
groups 𝖴⁰ = `New.Shape.Form.besselU0` and 𝖴 = `New.Shape.Form.besselU`, and measures on them. It
then defines Bessel functions on `G₁`.

## Main definitions and results

* `New.exists_besselU_mul_toBesselH`: for N a unit, a coefficient ring with an element of trace one
  and an invertible hermitian form, every element of `besselS` is a product `u h` with `u` in
  `besselU` and `h` in the image of `New.toBesselH`.
* `New.Shape.G₁`, `New.Shape.J₁`: the group and its form.
* `New.RealPlace.unipotentOf`, `New.RealPlace.mem_besselU0_iff_unipotentOf`: a parametrization of
  the unipotent group `New.Shape.Form.besselU0` that fixes the frame.
* `New.RealPlace.embedH`: the unitary group of the `x_i` inside `G₁`.
* `New.Shape.besselHaar₀`, `New.Shape.besselHaar`: measures on 𝖴⁰ and 𝖴, pushed forward from
  Lebesgue measure on the parameters and, for 𝖴, from its product with the measure on 𝖴⁰.
* `New.IsBesselFunction`: bounded measurable functions that transform by a character under the
  unipotent group `New.Shape.Form.besselU` and by `rep` under `U(κ)`.

Notions from other files:
* `New.Shape.Form.splitGram T`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T. Identity blocks pair the first and last ϱ indices, T is the middle block, and all other
  entries are zero.
* `New.inclMatrix`: for a map u : m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.frameMatrix`: the square submatrix on the rows and columns of the frame.
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by the unipotent group 𝖴 =
  `New.Shape.Form.besselU` and the fixer H = `New.Shape.Form.besselH` of the basis vectors that
  are not indexed by κ.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`
and `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

/-!
## The real group G₁, frame and column matrices, free-entry coordinates

Definitions for the archimedean group `New.Shape.G₁`, the unitary group of the complex form
`New.Shape.J₁`. Its basis is `e_a`, `x_i`, `z`, `e*_a`, indexed by `New.Shape.BesselIndex`, also
written `SplitIndex 𝔰.ϱ 𝔰.MiddleIndex` or `Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ`, as `inl a`,
`inr (inl (inl i))`, `inr (inl (inr ()))`, `inr (inr a)`. The frame `New.Shape.besselFrame` is
`(f_0, …, f_ϱ) = (e_0, …, e_{ϱ-1}, z)`.
-/

section RealFrame

open _root_.GRHReadable.Matrix _root_.Matrix

 namespace New

namespace RealPlace

/-! ### Upper unitriangular matrices, and properties of `J₁` -/

end RealPlace

end New

end RealFrame

/-!
## Explicit elements of 𝖴⁰, H and 𝖴 in G₁

Explicit matrices for subgroups of the unitary group `New.Shape.G₁` of the form `New.Shape.J₁`, with
basis `e_a`, `x_i`, `z`, `e*_a`.

* `New.RealPlace.liftUnitriangular`: an element of `New.Shape.Form.besselU` with a given
  unitriangular block on the frame.
-/

section UnipotentCoords

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

/-! ### Matrices of basis columns -/

variable [Fintype m]

/-! ### The explicit elements -/

/-! ### Membership in the subgroups -/

/-- If `embedH h`, which acts by the unitary matrix h on the span of the `x_i`, lies in the
frame-fixing unipotent group 𝖴⁰ = `besselU0`, then it is trivial. -/
lemma embedH_eq_one_of_mem_besselU0 {h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)}
    (h_mem : embedH h ∈ besselU0) : embedH h = 1 := by
  -- The levels of the `x_i` are equal, so the block of an element of `besselU` there is the
  -- identity; this block of `embedH h` is h.
  have h_block (a b : 𝔰.κ) : h.val.val a b = (1 : Matrix _ _ ℂ) a b := by
    simpa [val_toBesselH_apply_coe, Matrix.one_apply] using
      mem_besselU.1 (mem_besselU0_iff.1 h_mem).1 (𝔰.indexX₀ a) (𝔰.indexX₀ b) le_rfl
  simp [embedH, show h = 1 from Subtype.ext (Units.ext (Matrix.ext h_block))]

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

/-- The convolution `y ↦ ∫ x (a⁻¹) F (y a) da` of a vector-valued function `F` with a complex
function `x` on `G`. -/
noncomputable def convolve {G E : Type*} [Group G] [MeasureSpace G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : G → E) (x : G → ℂ) (y : G) : E :=
  ∫ a : G, x a⁻¹ • F (y * a)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.SchurBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Traces and L² bounds for Bessel functions

This file collects tools for estimating integrals of Bessel functions. It writes σ(u) + conj σ(u⁻¹),
for the sum σ(u) of simple root entries, as a trace against a fixed matrix. It proves abstract `L²`
bounds for convolutions on a unimodular group, and shows that norms of Bessel functions are
invariant under the Bessel subgroup `S = New.Shape.Form.besselS`.

## Main definitions and results

* `New.Filling.besselCharMatrix`, `New.Filling.trace_besselCharMatrix_mul`: a fixed matrix C with
  tr(C u) = σ(u) + conj σ(u⁻¹) for every isometry u of the form `New.Shape.Form.splitGram`.
* `New.IsBoundedMeasurable.integral_inner_translate`: if `F * ψ = F` for an idempotent kernel `ψ`
  with `ψ 1 = d`, the inner products of the right translates of `F` are values of `ψ / d` times
  `‖F‖²`.
* `New.IsIdempotentKernel.enorm_integral_convolve_sq_le`: Schur's bound for a family of vectors of a
  Hilbert space with these inner products.
* `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le`: the bound for `F * x` convolved once
  more with an integrable function.
* `New.IsBesselFunction.enorm_besselS_mul`: the norm of `W (s y)` equals that of `W y` for `s` in
  `S`.

Notions from other files:
* `New.convolve F x`: The function `y ↦ ∫ x a⁻¹ • F (y * a)`.
* `New.IsIdempotentKernel ψ`: `ψ` is continuous and integrable, `ψ g⁻¹ = conj (ψ g)`, `ψ 1 ≠ 0`,
  and `ψ * δ_t * ψ = (ψ t⁻¹ / ψ 1) ψ`.
* `New.orbitMeasure ρ volume`: A measure on `G` against which a left `S`-invariant function has the
  same integral as on `S \ G`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` and `Lib.DiscreteSeries.CuspKernel` for
sources.
-/

/-!
## The sum of the simple root entries as a trace against a fixed matrix

Let σ(u) = `New.simpleRootSum` u be the sum of the entries of u just above the diagonal on the frame
(e_0, …, e_{ϱ-1}, z) (`New.Shape.besselFrame`). Here A is a commutative star ring.
-/

namespace New.Filling

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset


/-- The matrix C, indexed by the Bessel index set, for which tr(C u) is the sum of the entries
u_{j,j+1} on the frame (e_0, …, e_{ϱ-1}, z) plus the entries of J u in row `besselFrame a.succ` and
column `eStar a`, for a : Fin ϱ. Here J = `New.Shape.Form.splitGram` T. -/
noncomputable def besselCharMatrix {A : Type*} {𝔰 : Shape} [CommRing A] (T : 𝔰.Form A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  of fun y x ↦
    ∑ a : Fin 𝔰.ϱ,
      ((if .inl a = x then (if 𝔰.besselFrame a.succ = y then 1 else 0) else 0) +
        if eStar a = y then T.splitGram (𝔰.besselFrame a.succ) x else 0)

variable {A : Type} {𝔰 : Shape} [CommRing A] {T : 𝔰.Form A} [StarRing A]
/-- For u in `T.G`, an isometry of the form, so J u = (u⁻¹)ᴴ J for J = `New.Shape.Form.splitGram` T,
tr(Cu) = σ(u) + conj σ(u⁻¹), where C = `New.Filling.besselCharMatrix` T and σ = `New.simpleRootSum`
sums the entries u_{j,j+1} on the frame. -/
lemma trace_besselCharMatrix_mul (u : T.G) :
    (besselCharMatrix T * u.val.val).trace = simpleRootSum u + star (simpleRootSum u⁻¹) := by
  -- The first summand of `besselCharMatrix T` picks the entries of `u` that make up
  -- `simpleRootSum u`. The second picks entries of `J u`, where `J = T.splitGram`, and
  -- `J u = (u⁻¹)ᴴ J` turns them into conjugates of the entries of `u⁻¹` that make up
  -- `simpleRootSum u⁻¹`.
  have h_unitary : T.splitGram * u.val.val = u⁻¹.val.valᴴ * T.splitGram := by
    simpa using U.form_mul_inv_eq u⁻¹
  have h_trace : (besselCharMatrix T * u.val.val).trace = ∑ a : Fin 𝔰.ϱ,
      (u.val.val (.inl a) (𝔰.besselFrame a.succ) +
        (T.splitGram * u.val.val) (𝔰.besselFrame a.succ) (eStar a)) := by
    -- The instantiated `sum_comm` moves the frame index outwards; the sums stay over one type.
    simp [besselCharMatrix, trace, mul_apply, sum_mul, add_mul, sum_add_distrib,
      @sum_comm (Fin _), -Fintype.sum_sum_type]
  have h_dual (a : Fin 𝔰.ϱ) : (T.splitGram * u.val.val) (𝔰.besselFrame a.succ) (eStar a) =
      star (u⁻¹.val.val (.inl a) (𝔰.besselFrame a.succ)) := by
    rw [h_unitary]
    simp [mul_apply]
  simp [h_trace, h_dual, simpleRootSum, sum_add_distrib]

/-- On the Bessel subgroup S (`New.Shape.Form.besselS`), σ(u⁻¹) = −σ(u), where σ is the sum
`New.simpleRootSum` of the entries just above the diagonal on the frame. -/
lemma simpleRootSum_inv (u : T.G) (hu : u ∈ besselS) : simpleRootSum u⁻¹ = -simpleRootSum u := by
  -- `simpleRootSum` is additive on `besselS` and vanishes at `1 ∈ besselH`.
  rw [eq_neg_iff_add_eq_zero, ← simpleRootSum_mul (inv_mem hu) hu, inv_mul_cancel,
    simpleRootSum_eq_zero_of_mem_besselH (one_mem _)]

end New.Filling

/-!
## Schur orthogonality and L² bounds for convolutions

Let `G` be a unimodular group. Write `F * x` for `New.convolve F x`, the function
`y ↦ ∫ x a⁻¹ • F (y * a)`.
-/

section BesselSchurBound

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ContinuousLinearMap _root_.InnerProductSpace _root_.ENNReal

namespace New

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G]
  {F : G → E}
  [BorelSpace G] [(volume : Measure G).IsHaarMeasure] {x z ψ c : G → ℂ} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {ν : Measure G} [SFinite ν] {S : Subgroup G}
  {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G] [ρ.IsInvInvariant] {d : ℝ}

/-! ### General facts on integrals and the convolution -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [(volume : Measure G).IsHaarMeasure] [InnerProductSpace ℂ E] [CompleteSpace E] [SFinite ν] in
/-- If `F` is integrable and essentially bounded for `ν`, the lower integral of `‖F‖ₑ ^ 2` is the
Bochner integral of `‖F‖ ^ 2`. -/
lemma lintegral_enorm_sq (hF_int : Integrable F ν) (h_top : MemLp F ∞ ν) :
    ∫⁻ y : G, ‖F y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y : G, ‖F y‖ ^ 2 ∂ν) := by
  have h_sq_int := hF_int.norm.mul_of_top_left h_top.norm
  simpa [sq] using (ofReal_integral_norm_eq_lintegral_enorm h_sq_int).symm

/-- Schur's orthogonality relation for an idempotent kernel `ψ`:
`∫ ψ a⁻¹ * ψ (g * (a * y)) da = ψ g / ψ 1 * ψ y`, where `ψ a⁻¹ = conj (ψ a)`. -/
theorem IsIdempotentKernel.integral_inv_mul_translate [(volume : Measure G).IsMulRightInvariant]
    [LocallyCompactSpace G] [PolishSpace G] (hψ : IsIdempotentKernel ψ) (g y : G) :
    ∫ a : G, ψ a⁻¹ * ψ (g * (a * y)) = ψ g / ψ 1 * ψ y := by
  -- The convolution identity of the kernel, after the substitution `a ↦ a⁻¹`.
  rw [← integral_inv_eq_self]
  simpa [mul_assoc] using hψ.convolution_eq g⁻¹ y

/-- For an idempotent kernel `ψ` and a function `x` with `ψ * x = x`, the function
`x⋆ y = conj (x y⁻¹)`, written `⟪x y⁻¹, 1⟫` here, satisfies `x⋆ * ψ = x⋆`. -/
theorem convolve_star (hψ : IsIdempotentKernel ψ) (hx_conv : convolve ψ x = x) :
    convolve (fun y : G ↦ ⟪x y⁻¹, 1⟫_ℂ) ψ = fun y : G ↦ ⟪x y⁻¹, 1⟫_ℂ := by
  -- Conjugate `ψ * x = x` at `y⁻¹`, substitute `a ↦ y⁻¹ * a` and use that `ψ a⁻¹ = conj (ψ a)`.
  funext y
  rw [convolve, ← integral_mul_left_eq_self _ y⁻¹]
  have h_conj : starRingEnd ℂ (x y⁻¹) =
      ∫ a : G, starRingEnd ℂ (x a⁻¹) * starRingEnd ℂ (ψ (y⁻¹ * a)) := by
    simp [← congrFun hx_conv y⁻¹, convolve, ← integral_conj]
  simp [h_conj, ← hψ.apply_inv, mul_comm]

variable [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]

/-- The convolution of two integrable functions is integrable. -/
theorem integrable_convolve (hx : Integrable x) (hz : Integrable z) :
    Integrable (convolve x z) :=
  (integral_skew_product (map_mul_right_eq_self _) (hz.comp_inv.mul_prod hx)).1

/-- On a second countable locally compact group G with two-sided Haar measure, for F : G → E
bounded and strongly measurable, E a Hilbert space, and x integrable, y ↦ ∫ x(a⁻¹) F(ya) da
is continuous. -/
theorem IsBoundedMeasurable.continuous_convolve (hF : IsBoundedMeasurable F)
    (hx : Integrable x) : Continuous (convolve F x) := by
  -- `convolve F x y` pairs the translate by `y` of `a ↦ x a⁻¹` in `L¹` with `F` in `L^∞`, and
  -- translation is continuous in `L¹`.
  have h_pairing : Continuous fun y : G ↦ (lsmul ℂ ℂ).lpPairing volume 1 ∞
      (DomMulAct.mk y⁻¹ • hx.comp_inv.toL1) hF.memLp_top.toLp := by fun_prop
  refine h_pairing.congr fun y ↦ ?_
  -- Write the pairing as an integral and substitute `a ↦ y * a`.
  have h_ae : (fun a : G ↦ (DomMulAct.mk y⁻¹ • hx.comp_inv.toL1) a • hF.memLp_top.toLp F a)
      =ᵐ[volume] fun a : G ↦ x (y⁻¹ * a)⁻¹ • F a :=
    (AEEqFun.coeFn_mk ..).smul hF.memLp_top.coeFn_toLp
  calc
    _ = ∫ a : G, x (y⁻¹ * a)⁻¹ • F a := (lpPairing_eq_integral ..).trans (integral_congr_ae h_ae)
    _ = convolve F x y := by
      rw [← integral_mul_left_eq_self _ y]
      simp [convolve]

/-- The convolution of a bounded strongly measurable function with an integrable function is
bounded and strongly measurable. -/
theorem IsBoundedMeasurable.convolve_right (hF : IsBoundedMeasurable F) (hx : Integrable x) :
    IsBoundedMeasurable (convolve F x) := by
  obtain ⟨C, hC⟩ := hF.bounded
  refine ⟨(hF.continuous_convolve hx).stronglyMeasurable, ∫ a : G, ‖x a⁻¹‖ * C, fun y ↦
    norm_integral_le_of_norm_le (hx.comp_inv.norm.mul_const C) (.of_forall fun a ↦ ?_)⟩
  grw [norm_smul, hC]

omit [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]
  [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in
/-- For bounded strongly measurable `F` and integrable `x`, the function `a ↦ x a • F (y * a)` is
integrable. -/
theorem IsBoundedMeasurable.integrable_smul (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (y : G) : Integrable fun a : G ↦ x a • F (y * a) :=
  hx.smul_of_top_left (hF.comp (measurable_const_mul y)).memLp_top

/-- Convolution is associative, `(F * x) * z = F * (x * z)`, for bounded strongly measurable `F`
and integrable `x` and `z`. -/
theorem IsBoundedMeasurable.convolve_assoc (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (hz : Integrable z) : convolve (convolve F x) z = convolve F (convolve x z) := by
  ext y
  -- Second part of `integral_conv`: two successive averages of the bounded function `F (y * ·)`
  -- are one average, against the convolution of the two weights.
  have h : ∫ b : G, z b⁻¹ • ∫ a : G, x a⁻¹ • F (y * (b * a)) =
      ∫ a : G, (∫ b : G, z b⁻¹ * x (b⁻¹ * a)⁻¹) • F (y * a) :=
    (integral_conv id hz.comp_inv hx.comp_inv (hF.comp (measurable_const_mul y))).2
  simpa [convolve, mul_assoc] using h

section Translates

omit [CompleteSpace E] [SFinite ν] in
/-- Let `F` be bounded and strongly measurable, with `F (s * y) = c s • F y` for `s` in the subgroup
`S`, where `|c g| = 1` for all `g : G`. Then a right translation does not change the distribution
of `‖F‖` for the measure `ν` on `G` that integrates over `S \ G` (`New.orbitMeasure`). -/
theorem IsBoundedMeasurable.identDistrib_norm_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (g : G) :
    ProbabilityTheory.IdentDistrib (fun y : G ↦ ‖F (y * g)‖) (fun y : G ↦ ‖F y‖) ν ν := by
  rw [← hν]
  refine identDistrib_orbitMeasure_mul_right g (fun (s : S) y ↦ ?_)
    hF.stronglyMeasurable.norm.measurable
  rw [Subgroup.smul_def, smul_eq_mul, hF_left _ s.2, norm_smul, hc, one_mul]

omit [CompleteSpace E] in
/-- If `x` is integrable and `F` is bounded, transforms under `S` by factors `c s` of modulus one
and is integrable for the measure `ν` of `S \ G`, then `(a, y) ↦ x a⁻¹ • F (y * a)` is integrable
for `volume.prod ν`. -/
theorem IsBoundedMeasurable.integrable_prod_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) :
    Integrable (fun p : G × G ↦ x p.1⁻¹ • F (p.2 * p.1)) (volume.prod ν) := by
  have hF_meas : StronglyMeasurable F := hF.stronglyMeasurable
  have shift (a : G) : ProbabilityTheory.IdentDistrib (fun y : G ↦ ‖F (y * a)‖)
      (fun y : G ↦ ‖F y‖) ν ν :=
    hF.identDistrib_norm_translate hν hc hF_left a
  have h_meas : AEStronglyMeasurable (fun p : G × G ↦ x p.1⁻¹ • F (p.2 * p.1)) (volume.prod ν) :=
    hx.comp_inv.1.comp_fst.smul (StronglyMeasurable.aestronglyMeasurable (by fun_prop))
  refine (integrable_prod_iff h_meas).2 ⟨.of_forall fun a ↦ Integrable.smul (x a⁻¹) ?_, ?_⟩
  · exact (integrable_norm_iff (StronglyMeasurable.aestronglyMeasurable (by fun_prop))).1
      ((shift a).integrable_iff.2 hF_int.norm)
  · simp only [norm_smul, integral_const_mul, (shift _).integral_eq]
    exact hx.comp_inv.norm.mul_const _

/-- Let `F` be bounded, integrable for the measure `ν` of `S \ G` and transform under `S` by
factors `c s` of modulus one, and let `x` be integrable. Then the `ν`-pairing with a bounded
strongly measurable function `h` commutes with the convolution `F * x` (`New.convolve`):
`∫ ⟪h y, (F * x) y⟫ ∂ν = ∫ x a⁻¹ * (∫ ⟪h y, F (y * a)⟫ ∂ν) da`. -/
theorem IsBoundedMeasurable.integral_inner_convolve (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) {h : G → E} (hh : IsBoundedMeasurable h) :
    ∫ y : G, ⟪h y, convolve F x y⟫_ℂ ∂ν =
      ∫ a : G, x a⁻¹ * ∫ y : G, ⟪h y, F (y * a)⟫_ℂ ∂ν := by
  obtain ⟨h_meas, C, hC⟩ := hh
  have h_prod := hF.integrable_prod_translate hν hc hF_left hF_int hx
  have h_int : Integrable (fun p : G × G ↦ ⟪h p.2, x p.1⁻¹ • F (p.2 * p.1)⟫_ℂ) (volume.prod ν) :=
    (h_prod.norm.const_mul C).mono'
      ((StronglyMeasurable.aestronglyMeasurable (by fun_prop)).inner h_prod.1)
      (.of_forall fun p ↦ (norm_inner_le_norm ..).trans (by grw [hC]))
  calc
    _ = ∫ y, (∫ a, ⟪h y, x a⁻¹ • F (y * a)⟫_ℂ) ∂ν := integral_congr_ae (.of_forall fun y ↦
      (integral_inner (hF.integrable_smul hx.comp_inv y) (h y)).symm)
    _ = ∫ a, ∫ y, ⟪h y, x a⁻¹ • F (y * a)⟫_ℂ ∂ν := (integral_integral_swap h_int).symm
    _ = _ := by simp only [inner_smul_right, integral_const_mul]

/-- Let `F * ψ = F` for an idempotent kernel `ψ` with `ψ 1 = d`, where `F` is bounded, transforms
under `S` by factors `c s` of modulus one and is integrable for the measure `ν` of `S \ G`. Then
the inner product in `L²(ν)` of the right translates of `F` by `a` and `b` is `ψ (a⁻¹ b) / d`
times the squared norm of `F`. -/
theorem IsBoundedMeasurable.integral_inner_translate (hν : orbitMeasure ρ volume = ν)
    (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F) {d : ℝ}
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hF_conv : convolve F ψ = F) (a b : G) :
    ∫ y : G, ⟪F (y * a), F (y * b)⟫_ℂ ∂ν = ψ (a⁻¹ * b) / d * (∫ y : G, ‖F y‖ ^ 2 ∂ν : ℝ) := by
  -- The coefficient `k` is reproduced by `ψ` on both sides, and `ψ * δ_t * ψ = (ψ t⁻¹ / d) ψ`;
  -- so `k = (ψ / d) * k 1`.
  have hF_meas : StronglyMeasurable F := hF.stronglyMeasurable
  obtain ⟨C, hC⟩ := hF.bounded
  let k (g : G) : ℂ := ∫ y : G, ⟪F y, F (y * g)⟫_ℂ ∂ν
  have shift (s t : G) : ∫ y : G, ⟪F (y * s), F (y * t)⟫_ℂ ∂ν = k (s⁻¹ * t) := by
    have h_inv (u : S) (y : G) :
        ⟪F (u • y), F (u • y * (s⁻¹ * t))⟫_ℂ = ⟪F y, F (y * (s⁻¹ * t))⟫_ℂ := by
      simp [Subgroup.smul_def, mul_assoc, hF_left _ u.2,
        mul_left_comm (c (u : G)), Complex.mul_conj', hc]
    have h_meas : StronglyMeasurable fun y : G ↦ ⟪F y, F (y * (s⁻¹ * t))⟫_ℂ := by fun_prop
    simpa [k, hν, mul_assoc] using (identDistrib_orbitMeasure_mul_right (ν := ρ) (μ := volume)
      s h_inv h_meas.measurable).integral_eq
  have k_inv (g : G) : k g⁻¹ = starRingEnd ℂ (k g) := by
    rw [← mul_one g⁻¹, ← shift, ← integral_conj]
    simp only [mul_one, inner_conj_symm]
  have k_bdd : IsBoundedMeasurable k := by
    refine ⟨StronglyMeasurable.integral_prod_right (f := fun g y ↦ ⟪F y, F (y * g)⟫_ℂ)
      (by fun_prop), ∫ y, ‖F y‖ * C ∂ν, fun g ↦ norm_integral_le_of_norm_le
        (hF_int.norm.mul_const C) (.of_forall fun y ↦ ?_)⟩
    exact (norm_inner_le_norm ..).trans (by grw [hC (y * g)])
  have right (g : G) : k g = ∫ t : G, ψ t⁻¹ * k (g * t) := calc
    k g = ∫ y : G, ⟪F (y * g⁻¹), convolve F ψ y⟫_ℂ ∂ν := by
      simpa only [hF_conv, inv_inv, mul_one] using (shift g⁻¹ 1).symm
    _ = ∫ t : G, ψ t⁻¹ * k (g * t) := by
      simp only [hF.integral_inner_convolve hν hc hF_left hF_int hψ.integrable
        (hF.comp (measurable_mul_const g⁻¹)), shift, inv_inv]
  have left (g : G) : k g = ∫ t : G, ψ t * k (t⁻¹ * g) := by
    rw [← inv_inv g, k_inv, right]
    simp [← integral_conj, ← k_inv, ← hψ.apply_inv]
  have key (g : G) : k g = ψ g / d * k 1 := calc
    k g = ∫ s : G, ψ s * ∫ t : G, ψ t⁻¹ * k (s⁻¹ * g * t) := by simp only [left g, ← right]
    _ = ∫ t : G, (∫ s : G, ψ s * ψ ((s * t)⁻¹ * g)) * k t := by
      simpa only [smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc] using
        (integral_conv (fun s ↦ s⁻¹ * g) hψ.integrable hψ.integrable.comp_inv k_bdd).2
    _ = ψ g / d * ∫ t : G, ψ t⁻¹ * k t := by
      simp only [hψ.convolution_eq, hψ_one, ← integral_const_mul]
      congr with t
      ring
    _ = ψ g / d * k 1 := by simp only [right 1, one_mul]
  rw [shift, key]
  simp [k, ← integral_complex_ofReal, inner_self_eq_norm_sq_to_K]

end Translates

/-- The average of the values of `F * x` against an integrable function `z` is the value at `1` of
the convolution of `F` with `x * (a ↦ z a⁻¹)`. -/
theorem IsBoundedMeasurable.integral_smul_convolve (hF : IsBoundedMeasurable F)
    (hx : Integrable x) (hz : Integrable z) :
    ∫ g : G, z g • convolve F x g = convolve F (convolve x fun a : G ↦ z a⁻¹) 1 := by
  rw [← hF.convolve_assoc hx hz.comp_inv]
  simp [convolve]

/-- For bounded strongly measurable `F` and integrable `x`, the inner product with a fixed vector
commutes with the integral `convolve F x g = ∫ x a⁻¹ • F (g * a)`. -/
theorem IsBoundedMeasurable.inner_convolve (hF : IsBoundedMeasurable F) (hx : Integrable x)
    (u : E) (g : G) : ⟪u, convolve F x g⟫_ℂ = ∫ a : G, x a⁻¹ * ⟪u, F (g * a)⟫_ℂ := by
  simp [convolve, ← integral_inner (hF.integrable_smul hx.comp_inv g), inner_smul_right]

omit [MeasureSpace G] [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [PolishSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in
/-- A map `w` of the group `G` into an inner product space with `⟪w a, w b⟫ = k (a⁻¹ * b)` for a
continuous function `k` is continuous. -/
theorem continuous_of_inner_eq {w : G → E} {k : G → ℂ} (hk : Continuous k)
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = k (a⁻¹ * b)) : Continuous w := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h_norm (b : G) : ‖w b - w a‖ = √(2 * (k 1).re - 2 * (k (b⁻¹ * a)).re) := by
    rw [← Real.sqrt_sq (norm_nonneg (w b - w a)), norm_sub_sq (𝕜 := ℂ)]
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), hw, inv_mul_cancel, RCLike.re_to_complex]
    ring_nf
  have h_cont : Continuous fun b : G ↦ √(2 * (k 1).re - 2 * (k (b⁻¹ * a)).re) := by fun_prop
  simpa [h_norm] using h_cont.tendsto a

/-- Schur's orthogonality relation on `G`: if `ψ` is a bounded idempotent kernel with `ψ 1 = d` and
`x` is integrable with `ψ * x = x`, then `∫ x (a⁻¹ g) * conj (x (b⁻¹ g)) dg` is
`ψ (a⁻¹ * b) / d` times the squared `L²` norm of `x`. -/
theorem IsIdempotentKernel.integral_mul_conj_translate (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) (a b : G) :
    ∫ g : G, x (a⁻¹ * g) * starRingEnd ℂ (x (b⁻¹ * g)) =
      ψ (a⁻¹ * b) / d * (∫ g : G, ‖x g‖ ^ 2 : ℝ) := by
  -- This is `integral_inner_translate` on `G` itself, for `y ↦ conj (x y⁻¹)`.
  obtain ⟨x_meas, C, hC⟩ : IsBoundedMeasurable x := by
    simpa only [hx_conv] using hψ_bdd.convolve_right hx
  have h_bdd : IsBoundedMeasurable fun y : G ↦ ⟪x y⁻¹, 1⟫_ℂ := ⟨by fun_prop, C, by simp [hC]⟩
  -- Take the trivial subgroup and the character `1`; the quotient measure is then `volume`.
  have h : ∫ y : G, ⟪⟪x (y * a)⁻¹, 1⟫_ℂ, ⟪x (y * b)⁻¹, 1⟫_ℂ⟫_ℂ =
      ψ (a⁻¹ * b) / d * (∫ y : G, ‖⟪x y⁻¹, 1⟫_ℂ‖ ^ 2 : ℝ) :=
    h_bdd.integral_inner_translate quotMeasure_bot (c := 1) (by simp) (by simp)
      (hx.comp_inv.inner_const (𝕜 := ℂ) 1) hψ hψ_one (convolve_star hψ hx_conv) a b
  rw [← integral_inv_eq_self]
  simpa [integral_inv_eq_self fun y ↦ ‖x y‖ ^ 2, mul_comm] using h

section Orbit

/-! The vectors `w a` below stand for the translates `π(a) v₀` of a vector `v₀` of a unitary
representation with `∫ ψ a⁻¹ • π(a) v₀ = v₀` and `‖v₀‖ ^ 2 = q`; only their inner products are
used. The vectors `convolve w x g = ∫ x a⁻¹ • w (g * a)` are the translates of one vector in the
closed span of the `w a`. -/
omit [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] [CompleteSpace E] in
/-- If `⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q` for an idempotent kernel `ψ` with `ψ 1 = d`, then `w` is
strongly measurable and bounded: it is continuous and `‖w a‖ ^ 2 = q`. -/
theorem IsIdempotentKernel.isBoundedMeasurable_of_inner_eq (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) : IsBoundedMeasurable w := by
  have w_cont : Continuous w :=
    continuous_of_inner_eq ((hψ.continuous.div_const _).mul_const _) hw
  have h_norm (a : G) : ‖w a‖ ^ 2 = q := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hw]
    simp [← hψ_one, hψ.apply_one_ne_zero]
  exact ⟨w_cont.stronglyMeasurable, √q, fun a ↦ Real.le_sqrt_of_sq_le (h_norm a).le⟩

/-- Let `ψ` be an idempotent kernel with `ψ 1 = d`, `x` integrable with `ψ * x = x`, and
`⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q`. Then the coefficient of `convolve w x g` with `w a` is
`q / d * x (a⁻¹ * g)`. -/
theorem IsIdempotentKernel.inner_convolve_eq (hx : Integrable x) (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) (a g : G) :
    ⟪w a, convolve w x g⟫_ℂ = q / d * x (a⁻¹ * g) := by
  calc ⟪w a, convolve w x g⟫_ℂ
    _ = ∫ t : G, x t⁻¹ * ⟪w a, w (g * t)⟫_ℂ :=
      (hψ.isBoundedMeasurable_of_inner_eq hψ_one hw).inner_convolve hx _ g
    _ = q / d * convolve ψ x (a⁻¹ * g) := by
      simp [hw, convolve, ← integral_const_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ = q / d * x (a⁻¹ * g) := by rw [hx_conv]

/-- For an idempotent kernel `ψ` with `ψ 1 = d`, an integrable `x` with `ψ * x = x` and vectors
with `⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q`, the squared norm of `convolve w x 1` is
`‖x‖₂ ^ 2 * q / d`. -/
theorem IsIdempotentKernel.norm_convolve_sq (hx : Integrable x) (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) :
    ‖convolve w x 1‖ ^ 2 = (∫ y : G, ‖x y‖ ^ 2) / d * q := by
  have h_point (a : G) : x a⁻¹ * ⟪convolve w x 1, w a⟫_ℂ = (‖x a⁻¹‖ ^ 2 / d * q : ℝ) := by
    rw [← inner_conj_symm, hψ.inner_convolve_eq hx hψ_one hx_conv hw, mul_one]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, mul_left_comm _ (_ / _ : ℂ),
      Complex.mul_conj']
    push_cast
    ring
  refine Complex.ofReal_injective ?_
  calc ((‖convolve w x 1‖ ^ 2 : ℝ) : ℂ)
    _ = ⟪convolve w x 1, convolve w x 1⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ a : G, x a⁻¹ * ⟪convolve w x 1, w a⟫_ℂ := by
      simpa only [one_mul] using
        (hψ.isBoundedMeasurable_of_inner_eq hψ_one hw).inner_convolve hx (convolve w x 1) 1
    _ = _ := by
      simp only [h_point, integral_complex_ofReal, integral_mul_const, integral_div,
        integral_inv_eq_self fun y : G ↦ ‖x y‖ ^ 2]

/-- Let `ψ` be an idempotent kernel with `ψ 1 = d`, `x` integrable with `ψ * x = x`, and
`⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q`. For `u` in the span of the `w a`, the coefficient
`g ↦ ⟪u, convolve w x g⟫` is integrable. -/
theorem IsIdempotentKernel.integrable_inner_convolve (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    Integrable fun g : G ↦ ⟪u, convolve w x g⟫_ℂ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    simpa only [hψ.inner_convolve_eq hx hψ_one hx_conv hw] using (hx.comp_mul_left a⁻¹).const_mul _
  | zero => simp
  | add u u' _ _ h h' => simpa only [inner_add_left] using h.fun_add h'
  | smul t u _ h => simpa only [inner_smul_left] using h.const_mul _

/-- Schur's orthogonality relation for the translates of `v = convolve w x 1` and finite
combinations `u`, `u'` of the vectors `w a`: `∫ ⟪u, convolve w x g⟫ * ⟪convolve w x g, u'⟫ dg` is
`‖v‖ ^ 2 / d * ⟪u, u'⟫`. Here `ψ` is a bounded idempotent kernel with `ψ 1 = d`, `x` is integrable
with `ψ * x = x`, and `⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q`. -/
theorem IsIdempotentKernel.integral_inner_convolve_mul (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) {u u' : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) (hu' : u' ∈ Submodule.span ℂ (Set.range w)) :
    ∫ g : G, ⟪u, convolve w x g⟫_ℂ * ⟪convolve w x g, u'⟫_ℂ =
      (‖convolve w x 1‖ ^ 2 / d : ℝ) * ⟪u, u'⟫_ℂ := by
  obtain ⟨v_meas, C, hC⟩ := (hψ.isBoundedMeasurable_of_inner_eq hψ_one hw).convolve_right hx
  have prod_int {u : E} (hu : u ∈ Submodule.span ℂ (Set.range w)) (u' : E) :
      Integrable fun g ↦ ⟪u, convolve w x g⟫_ℂ * ⟪convolve w x g, u'⟫_ℂ :=
    (hψ.integrable_inner_convolve hx hψ_one hx_conv hw hu).mul_bdd (c := C * ‖u'‖)
      (StronglyMeasurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun g ↦ (norm_inner_le_norm ..).trans (by grw [hC]))
  -- Both sides are sesquilinear in `u`, `u'`.
  induction hu, hu' using Submodule.span_induction₂ with
  | mem_mem u u' hu hu' =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hu'
    have h_point (g : G) : ⟪w a, convolve w x g⟫_ℂ * ⟪convolve w x g, w b⟫_ℂ =
        (q / d) ^ 2 * (x (a⁻¹ * g) * starRingEnd ℂ (x (b⁻¹ * g))) := by
      simp [← inner_conj_symm _ (w b), hψ.inner_convolve_eq hx hψ_one hx_conv hw]
      ring
    simp [h_point, integral_const_mul, hψ.integral_mul_conj_translate hx hψ_one hψ_bdd hx_conv, hw,
      hψ.norm_convolve_sq hx hψ_one hx_conv hw]
    ring
  | zero_left | zero_right => simp
  | add_left u₁ u₂ u' h₁ h₂ _ ih₁ ih₂ =>
    simp only [inner_add_left, add_mul, mul_add, integral_add (prod_int h₁ _) (prod_int h₂ _),
      ih₁, ih₂]
  | add_right u u₁ u₂ h _ _ ih₁ ih₂ =>
    simp only [inner_add_right, mul_add, integral_add (prod_int h _) (prod_int h _), ih₁, ih₂]
  | smul_left t u u' _ _ ih =>
    simp only [inner_smul_left, mul_assoc, integral_const_mul, ih]
    ring
  | smul_right t u u' _ _ ih =>
    simp only [inner_smul_right, mul_left_comm _ t, integral_const_mul, ih]

omit [CompleteSpace E] in
/-- If a vector `V` of an inner product space lies in the closure of a subspace `H` and
`‖⟪u, V⟫‖ ^ 2 ≤ B * ‖u‖ ^ 2` for every `u` in `H`, then `‖V‖ ^ 2 ≤ B`. -/
theorem enorm_sq_le_of_forall_mem_inner_sq_le {H : Submodule ℂ E} {V : E} {B : ℝ≥0∞}
    (hV : V ∈ closure (H : Set E)) (h_le : ∀ u ∈ H, ‖⟪u, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖u‖ₑ ^ 2) :
    ‖V‖ₑ ^ 2 ≤ B := by
  obtain h_top | h_fin := eq_or_ne B ∞
  · simp [h_top]
  have h_self : ‖⟪V, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖V‖ₑ ^ 2 := closure_minimal h_le
    (isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul h_fin).comp (by fun_prop))) hV
  have h_enorm : ‖⟪V, V⟫_ℂ‖ₑ = ‖V‖ₑ ^ 2 := by simp [inner_self_eq_norm_sq_to_K, ← ofReal_norm]
  rw [h_enorm, sq (‖V‖ₑ ^ 2)] at h_self
  -- Cancel the finite factor `‖V‖ ^ 2` if it is not zero.
  obtain h_zero | h_ne := eq_or_ne (‖V‖ₑ ^ 2) 0
  · simp [h_zero]
  exact (ENNReal.mul_le_mul_iff_left h_ne (by simp)).1 h_self

/-- **Schur's bound.** Let `ψ` be a bounded idempotent kernel with `ψ 1 = d`, `x` integrable with
`ψ * x = x`, and `⟪w a, w b⟫ = ψ (a⁻¹ * b) / d * q`. The average of the translates of
`v = convolve w x 1` against an integrable function `z` has squared norm at most
`‖v‖ ^ 2 ‖z‖₂ ^ 2 / d`. -/
theorem IsIdempotentKernel.enorm_integral_convolve_sq_le (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hψ_bdd : IsBoundedMeasurable ψ)
    (hx_conv : convolve ψ x = x) {w : G → E} {q : ℝ}
    (hw : ∀ a b : G, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * q) (hz : Integrable z) :
    ‖∫ g : G, z g • convolve w x g‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖convolve w x 1‖ ^ 2 / d) * ∫⁻ y : G, ‖z y‖ₑ ^ 2 := by
  -- Let `V` be the average. Orthogonality and the Cauchy–Schwarz inequality bound `⟪u, V⟫` for `u`
  -- in the span `H` of the `w a`. The bound passes to the closure of `H`, which contains `V`.
  have w_bdd : IsBoundedMeasurable w := hψ.isBoundedMeasurable_of_inner_eq hψ_one hw
  have v_bdd : IsBoundedMeasurable (convolve w x) := w_bdd.convolve_right hx
  set V : E := ∫ g : G, z g • convolve w x g
  set B : ℝ≥0∞ := .ofReal (‖convolve w x 1‖ ^ 2 / d) * ∫⁻ y : G, ‖z y‖ₑ ^ 2 with hB
  let H : Submodule ℂ E := Submodule.span ℂ (Set.range w)
  have inner_V (u : E) : ⟪u, V⟫_ℂ = ∫ g : G, z g * ⟪u, convolve w x g⟫_ℂ := by
    simpa [inner_smul_right] using (integral_inner (𝕜 := ℂ) (v_bdd.integrable_smul hz 1) u).symm
  have bound (u : E) (hu : u ∈ H) : ‖⟪u, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖u‖ₑ ^ 2 := by
    have coef_int := hψ.integrable_inner_convolve hx hψ_one hx_conv hw hu
    have coef_bdd : IsBoundedMeasurable fun g ↦ ⟪u, convolve w x g⟫_ℂ := by
      obtain ⟨v_meas, C, hC⟩ := v_bdd
      exact ⟨by fun_prop, ‖u‖ * C, fun g : G ↦ (norm_inner_le_norm ..).trans (by grw [hC g])⟩
    have orth : ∫ g, ‖⟪u, convolve w x g⟫_ℂ‖ ^ 2 = ‖convolve w x 1‖ ^ 2 / d * ‖u‖ ^ 2 := by
      have h_point (v : E) : ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [← inner_conj_symm v u, Complex.mul_conj']
      apply Complex.ofReal_injective
      simpa [h_point, inner_self_eq_norm_sq_to_K, ← integral_complex_ofReal] using
        hψ.integral_inner_convolve_mul hx hψ_one hψ_bdd hx_conv hw hu hu
    calc
      _ ≤ (∫⁻ g, ‖z g * ⟪u, convolve w x g⟫_ℂ‖ₑ) ^ 2 := by
        grw [inner_V, enorm_integral_le_lintegral_enorm]
      _ ≤ (∫⁻ g, ‖z g‖ₑ ^ 2) * ∫⁻ g, ‖⟪u, convolve w x g⟫_ℂ‖ₑ ^ 2 :=
        sq_lintegral_le (hz.1.enorm.pow_const 2) (coef_int.1.enorm.pow_const 2) (by simp [mul_pow])
      _ = B * ‖u‖ₑ ^ 2 := by
        rw [lintegral_enorm_sq coef_int coef_bdd.memLp_top, orth, ofReal_mul' (by positivity),
          ofReal_pow (norm_nonneg u), ofReal_norm, hB]
        ring
  have V_mem : V ∈ closure (H : Set E) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    intro u hu
    simp [inner_V, w_bdd.inner_convolve hx, Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self _)) hu]
  exact enorm_sq_le_of_forall_mem_inner_sq_le V_mem bound

end Orbit

/-! ### Schur's bound in `L²(S ∖ G)` -/

omit [SFinite ν] [CompleteSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G] [BorelSpace G]
  [(volume : Measure G).IsHaarMeasure] [InnerProductSpace ℂ E] in
/-- A bounded measurable function that is integrable for `ν` is square integrable for `ν`. -/
theorem IsBoundedMeasurable.memLp_two {f : G → E} (hf : IsBoundedMeasurable f)
    (h_int : Integrable f ν) : MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq_norm h_int.1).2
    ((h_int.norm.mul_of_top_left hf.memLp_top.norm).congr (.of_forall fun _ ↦ (sq _).symm))

omit [IsTopologicalGroup G] [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G]
  [PolishSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure] in
/-- The value at `1` of an idempotent kernel, if real, is nonnegative: it is the integral of the
squared absolute value of the kernel. -/
theorem IsIdempotentKernel.apply_one_nonneg (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) :
    0 ≤ d := by
  have h : (d : ℂ) = (∫ g : G, ‖ψ g‖ ^ 2 : ℝ) := by
    simpa [hψ_one, hψ.apply_inv, Complex.mul_conj', ← integral_complex_ofReal] using
      (hψ.convolution_self 1).symm
  rw [Complex.ofReal_injective h]
  positivity

/-- Schur's bound in `L²(S ∖ G)`, for the vector `F * x` in the closed span of the right translates
of `F`, where `G` is a locally compact Polish group with Haar measure `volume`. Here
`ν = orbitMeasure ρ volume` is a measure on `G` that integrates over `S ∖ G`, for an s-finite,
inversion-invariant measure `ρ` on the subgroup `S` admitting a cutoff. The bounded measurable `F`
is integrable for `ν` and transforms under `S` by factors `c s` of modulus one; `ψ` is a bounded
idempotent kernel with `ψ 1 = d` and `F * ψ = F`; the integrable `x` has `ψ * x = x`; and `z` is any
integrable function on `G`. The squared `ν`-norm of `(F * x) * (a ↦ z a⁻¹)` is then at most
`‖x‖₂ ^ 2 ‖F‖₂ ^ 2 ‖z‖₂ ^ 2 / d ^ 2`. -/
theorem IsBoundedMeasurable.lintegral_sq_convolve_convolve_le
    (hν : orbitMeasure ρ volume = ν) (hc : ∀ s : G, ‖c s‖ = 1) (hF : IsBoundedMeasurable F)
    {d : ℝ} (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y) (hF_int : Integrable F ν)
    (hx : Integrable x) (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d) (hF_conv : convolve F ψ = F)
    (hψ_bdd : IsBoundedMeasurable ψ) (hx_conv : convolve ψ x = x) (hz : Integrable z) :
    ∫⁻ y : G, ‖convolve (convolve F x) (fun a : G ↦ z a⁻¹) y‖ₑ ^ 2 ∂ν ≤
      ENNReal.ofReal ((∫ y : G, ‖x y‖ ^ 2) / d) *
        (ENNReal.ofReal d⁻¹ * ∫⁻ y : G, ‖F y‖ₑ ^ 2 ∂ν) * ∫⁻ y : G, ‖z y‖ₑ ^ 2 := by
  -- Let `w a` be the translates of `F` in `L²(ν)` and `Z = x * (a ↦ z a⁻¹)`. Schur's bound holds
  -- for the vector `convolve w Z 1 = ∫ Z a⁻¹ • w a`. The function `Φ = F * Z` on the left has
  -- `⟪Φ, Φ⟫ = ⟪Φ, convolve w Z 1⟫` by Fubini's theorem, so `‖Φ‖ ≤ ‖convolve w Z 1‖`.
  have translate_memLp (a : G) : MemLp (fun y : G ↦ F (y * a)) 2 ν :=
    have h_bdd : IsBoundedMeasurable fun y : G ↦ F (y * a) := hF.comp (measurable_mul_const a)
    h_bdd.memLp_two ((integrable_norm_iff h_bdd.stronglyMeasurable.aestronglyMeasurable).1
      ((hF.identDistrib_norm_translate hν hc hF_left a).integrable_iff.2 hF_int.norm))
  let w (a : G) : Lp E 2 ν := (translate_memLp a).toLp _
  have inner_toLp {f g : G → E} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ y, ⟪f y, g y⟫_ℂ ∂ν :=
    integral_congr_ae (hf.coeFn_toLp.comp₂ _ hg.coeFn_toLp)
  have hw (a b : G) : ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / d * (∫ y : G, ‖F y‖ ^ 2 ∂ν : ℝ) :=
    (inner_toLp ..).trans (hF.integral_inner_translate hν hc hF_left hF_int hψ hψ_one hF_conv a b)
  have w_bdd : IsBoundedMeasurable w := hψ.isBoundedMeasurable_of_inner_eq hψ_one hw
  let Z : G → ℂ := convolve x fun a : G ↦ z a⁻¹
  have Z_int : Integrable Z := integrable_convolve hx hz.comp_inv
  have Φ_bdd : IsBoundedMeasurable (convolve F Z) := hF.convolve_right Z_int
  have Φ_int : Integrable (convolve F Z) ν :=
    (hF.integrable_prod_translate hν hc hF_left hF_int Z_int).integral_prod_right
  let Φ : Lp E 2 ν := (Φ_bdd.memLp_two Φ_int).toLp _
  have hd_nonneg : 0 ≤ d := hψ.apply_one_nonneg hψ_one
  have schur_le : ‖convolve w Z 1‖ₑ ^ 2 ≤ .ofReal ((∫ y, ‖x y‖ ^ 2) / d) *
      (.ofReal d⁻¹ * .ofReal (∫ y, ‖F y‖ ^ 2 ∂ν)) * ∫⁻ y, ‖z y‖ₑ ^ 2 := by
    have schur := hψ.enorm_integral_convolve_sq_le hx hψ_one hψ_bdd hx_conv hw hz
    rwa [w_bdd.integral_smul_convolve hx hz, hψ.norm_convolve_sq hx hψ_one hx_conv hw,
      mul_div_assoc, div_eq_inv_mul (∫ y, ‖F y‖ ^ 2 ∂ν), ofReal_mul (by positivity),
      ofReal_mul (by positivity)] at schur
  have Φ_inner : ⟪Φ, Φ⟫_ℂ = ⟪Φ, convolve w Z 1⟫_ℂ := by
    rw [inner_toLp, hF.integral_inner_convolve hν hc hF_left hF_int Z_int Φ_bdd,
      w_bdd.inner_convolve Z_int]
    simp only [Φ, w, inner_toLp, one_mul]
  have Φ_le : ‖Φ‖ ≤ ‖convolve w Z 1‖ := by
    have h : ‖Φ‖ * ‖Φ‖ ≤ ‖Φ‖ * ‖convolve w Z 1‖ := by
      grw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), Φ_inner, re_inner_le_norm]
    nlinarith [norm_nonneg Φ, norm_nonneg (convolve w Z 1)]
  have Φ_norm : ∫ y, ‖convolve F Z y‖ ^ 2 ∂ν = ‖Φ‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h : ⟪Φ, Φ⟫_ℂ = ∫ y : G, ⟪convolve F Z y, convolve F Z y⟫_ℂ ∂ν := inner_toLp _ _
    simpa [inner_self_eq_norm_sq_to_K, ← integral_complex_ofReal] using h.symm
  calc
    _ = .ofReal (‖Φ‖ ^ 2) := by
      rw [hF.convolve_assoc hx hz.comp_inv, lintegral_enorm_sq Φ_int Φ_bdd.memLp_top, Φ_norm]
    _ ≤ ‖convolve w Z 1‖ₑ ^ 2 := by grw [Φ_le, ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := by rwa [lintegral_enorm_sq hF_int hF.memLp_top]

end New

end BesselSchurBound

/-!
## Left invariance of norms of Bessel functions under the Bessel subgroup

A Bessel function (`New.IsBesselFunction rep W`) is a bounded strongly measurable vector-valued
function on `New.Shape.G₁` that transforms on the left by a character under the unipotent group
`New.Shape.Form.besselU` and by the unitary representation `rep` under `New.RealPlace.embedH`.
Together these generate the Bessel subgroup `S = New.Shape.Form.besselS`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

/-! ### The Lie algebra and the exponential map -/

/-! ### Parameters and weights -/

/-! ### The compact subgroup -/

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

/-- The order o has distinct values and puts every index of sign +1 before every index of sign
−1. -/
def IsPosFirstOrder : Prop := o.Injective ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁

Let `𝔰` be a shape and let 𝖴⁰ ⊆ 𝖴 be the Bessel unipotent subgroups (`New.Shape.Form.besselU0`,
`New.Shape.Form.besselU`) of the unitary group `𝔰.G₁`, which is `(𝔰.middleGram 1).G` (so 𝖴⁰ is
`(𝔰.middleGram 1).besselU0`). The elements of 𝖴 are block upper unitriangular for the levels of the
basis indices, and 𝖴⁰ also fixes the frame e_0, …, e_{ϱ-1}, z. The measures `New.Shape.besselHaar₀`
on 𝖴⁰ and `New.Shape.besselHaar` on 𝖴 are images of Lebesgue measure under explicit
parametrisations.

## Main definitions and results

* `New.RealPlace.injective_freeEntries_besselU0`, `New.RealPlace.injective_freeEntries_besselU`: the
  free entries (`New.RealPlace.freeEntries`: the entries at the free positions in the rows e_a, plus
  the imaginary parts at (e_a, e*_a)) are injective on 𝖴⁰ and on 𝖴.
* `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`,
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`: the free entries carry these measures to
  Lebesgue measure.
* `New.RealPlace.isUnimodularHaar_besselHaar₀`: `New.Shape.besselHaar₀` is a two-sided Haar measure
  (`New.RealPlace.IsUnimodularHaar`). An instance gives the same for `New.Shape.besselHaar`.
* `New.RealPlace.eichlerVectors`, `New.RealPlace.eichlerScalars`: the matrices ω and μ that describe
  an element of 𝖴⁰ as an Eichler map with matrix entries (`New.RealPlace.eichlerMatrix`).
* `New.RealPlace.homogeneousBall`: the balls ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ² in 𝖴⁰. Radii add under multiplication
  (`New.RealPlace.mul_mem_homogeneousBall`), and the volume is proportional to a power of the radius
  (`New.RealPlace.besselHaar₀_homogeneousBall`).
* `New.RealPlace.exists_tube`: there is a compact set whose slices along 𝖴⁰ have controlled measure
  (`New.RealPlace.IsTube`).

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1.
* `New.Shape.BesselIndex`: The index set of the basis e_a; x_i (i in κ), z; e*_a, where a runs over
  `Fin ϱ`. The level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a (a counted from 0).

## Relation to the literature

No Bessel model is constructed here. This file gives coordinates and Lebesgue–Haar measure on the
unipotent radical and on its subgroup fixing the frame, balls and tubes for the latter, and the
σ-finiteness of Haar measures on the ambient unitary group. Source for the setting: H. Xue, Bessel
models for real unitary groups: the tempered case, Duke Math. J. 172 (2023) 995-1031; R.
Beuzart-Plessis, Astérisque 418 (2020).
-/

/-!
## Unimodular Haar measures on 𝖴 and 𝖴⁰, dilations and tubes

Right translations act on the free entries by volume preserving maps
(`New.RealPlace.exists_measurePreserving_freeEntries`), which gives right invariance. Conjugations
by the Bessel subgroup keep Haar measure (`New.RealPlace.measurePreserving_conj_bessel`) because
dilations (`New.RealPlace.exists_dilation`) conjugate each element of 𝖴 into one fixed ball.
`New.RealPlace.IsUnimodularHaar.of_freeEntries` combines the two for a subgroup of 𝖴 cut out by
prescribing entries.
-/

section UnipotentMeasure

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.New.BesselIndex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.Fin _root_.Matrix.Fin

variable {𝔰 : Shape}

/-- 𝖴⁰ is cut out by entries: an element u of G₁ lies in 𝖴⁰ if and only if its entries agree with
those of the identity matrix at every position (i, j) on or below the level diagonal
(level j ≤ level i) and at every position in a column of the frame e_0, …, e_{ϱ-1}, z. -/
lemma mem_besselU0_iff_apply {u : 𝔰.G₁} :
    u ∈ besselU0 ↔ ∀ i j : 𝔰.BesselIndex, level j ≤ level i ∨ j ∈ Set.range 𝔰.besselFrame →
      u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j := by
  -- The two cases of the disjunction are the two conditions in the definition of 𝖴⁰.
  simp_rw [or_imp, forall_and]
  rfl

/-! ### The dilation and conjugation invariance -/

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.QuadricBlocks
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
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

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Sum _root_.Set.Sum _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {B κ : Type} [Fintype B] [Fintype κ] {S : Set A} {M : ℝ≥0∞}

/-- The box of S in A^κ has volume vol(S)^(card κ). -/
lemma volume_coordinateBox (κ : Type) [Fintype κ] (S : Set A) :
    volume (coordinateBox κ S) = volume S ^ card κ := by
  have h_box : coordinateBox κ S = univ.pi fun _ : κ ↦ S := Set.ext fun x ↦ by simp
  rw [h_box, volume_pi_pi, Finset.prod_const, Finset.card_univ]

namespace Place

/-- The measure ρ on A^κ is solved in the block of coordinates `blk`: it is the volume in the other
coordinates w times measures ζ(w) in the coordinates of the block. The ζ(w) form an s-finite kernel,
and each gives mass at most M to the box of S, the vectors with all coordinates in S. -/
def IsSolvedIn (blk : B → κ) (ρ : Measure (κ → A)) (S : Set A) (M : ℝ≥0∞) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (e : η ⊕ B ≃ κ) (ζ : Kernel (η → A) (B → A)),
    e ∘ inr = blk ∧ IsSFiniteKernel ζ ∧
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ (p.1 ⊕ᵥ p.2) ∘ e.symm) (volume ⊗ₘ ζ) ρ ∧
    ∀ w : η → A, ζ w (coordinateBox B S) ≤ M

/-- The volume is solved in any block: it is the volume in the other coordinates times the volume in
the coordinates of the block. Any bound M for the volume of the box of S in A^B may be taken. -/
lemma isSolvedIn_volume {blk : B → κ} (h_inj : Injective blk) (hM : volume S ^ card B ≤ M) :
    IsSolvedIn blk (volume : Measure (κ → A)) S M := by
  obtain ⟨η, _, e, he⟩ := exists_equiv_comp_inr_eq h_inj
  let ζ : Kernel (η → A) (B → A) := .const _ volume
  refine ⟨η, inferInstance, e, ζ, he, inferInstance, ?_, fun _ ↦ ?_⟩
  · rw [compProd_const]
    exact measurePreserving_sumElim_comp_symm e
  · rwa [Kernel.const_apply, volume_coordinateBox]

/-- For hermitian r the index `quadricIndex r` is δr, where δ is the skew unit of the place. -/
lemma coe_quadricIndex {r : A} (hr : star r = r) : (quadricIndex r : A) = P.skewUnit * r := by
  simp only [quadricIndex, star_mul', star_skewUnit, hr]
  linear_combination P.skewUnit * r * P.element_add_star

/-- Let the measures l(b) disintegrate μ along h(x, x) = x̄ᵀJx. Then ∫ G(index of h(x, x), x) dμ is
the double integral of G(b, x) against dl(b) and the Haar measure ν = `skewMeasure` of skew b. Here
the index of r is `quadricIndex r`, which is δr for hermitian r. -/
lemma IsDisintegration.lintegral_quadricIndex {μ : Measure (κ → A)} {J : Matrix κ κ A}
    {l : skewAdjoint A → Measure (κ → A)} (hl : IsDisintegration μ J l)
    {G : skewAdjoint A × (κ → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A, G (quadricIndex (star x ⬝ᵥ J *ᵥ x), x) ∂μ =
      ∫⁻ b : skewAdjoint A, ∫⁻ x : κ → A, G (b, x) ∂l b ∂skewMeasure := by
  have h_index (b : skewAdjoint A) : quadricIndex (P.skewUnit⁻¹.val * b.val) = b := by
    have h_hermitian : star (P.skewUnit⁻¹.val * b.val) = P.skewUnit⁻¹.val * b.val := by simp
    ext
    rw [coe_quadricIndex h_hermitian, Units.mul_inv_cancel_left]
  simpa only [h_index] using
    hl.lintegral_eq (fun p : A × (κ → A) ↦ G (quadricIndex p.1, p.2)) (by fun_prop)

/-- Let the s-finite kernels l and l' disintegrate μ and μ' along the forms J and J', so that l(b)
lives on the vectors whose value under the form has index b (`quadricIndex`). On the quadric of
index β of the sum of the forms, one may let the first vector run freely and solve for the second,
or the reverse: the two iterated integrals agree. -/
theorem IsDisintegration.lintegral_lintegral_comm {μ : Measure (κ → A)} {μ' : Measure (B → A)}
    {J : Matrix κ κ A} {J' : Matrix B B A} {l : Kernel (skewAdjoint A) (κ → A)}
    {l' : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : IsDisintegration μ J l) (hl' : IsDisintegration μ' J' l') (β : skewAdjoint A)
    {f : (κ → A) × (B → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : κ → A, ∫⁻ z : B → A, f (y, z) ∂l' (β - quadricIndex (star y ⬝ᵥ J *ᵥ y)) ∂μ =
      ∫⁻ z : B → A, ∫⁻ y : κ → A, f (y, z) ∂l (β - quadricIndex (star z ⬝ᵥ J' *ᵥ z)) ∂μ' := by
  let k : Kernel (skewAdjoint A × (κ → A)) (B → A) :=
    l'.comap (fun p : skewAdjoint A × (κ → A) ↦ β - p.1) (by fun_prop)
  let k' : Kernel (skewAdjoint A × (B → A)) (κ → A) :=
    l.comap (fun p : skewAdjoint A × (B → A) ↦ β - p.1) (by fun_prop)
  have h_meas : Measurable fun p : skewAdjoint A × (κ → A) ↦
      ∫⁻ z : B → A, f (p.2, z) ∂l' (β - p.1) :=
    Measurable.lintegral_kernel_prod_right (κ := k) (by fun_prop)
  have h_meas' : Measurable fun p : skewAdjoint A × (B → A) ↦
      ∫⁻ y : κ → A, f (y, p.2) ∂l (β - p.1) :=
    Measurable.lintegral_kernel_prod_right (κ := k') (by fun_prop)
  calc
    _ = ∫⁻ b : skewAdjoint A, ∫⁻ y : κ → A, ∫⁻ z : B → A, f (y, z) ∂l' (β - b) ∂l b ∂skewMeasure :=
      hl.lintegral_quadricIndex h_meas
    _ = ∫⁻ b : skewAdjoint A, ∫⁻ y : κ → A, ∫⁻ z : B → A, f (y, z) ∂l' b ∂l (β - b)
          ∂skewMeasure := by
      rw [← lintegral_sub_left_eq_self _ β]
      simp only [_root_.sub_sub_cancel]
    _ = ∫⁻ b : skewAdjoint A, ∫⁻ z : B → A, ∫⁻ y : κ → A, f (y, z) ∂l (β - b) ∂l' b ∂skewMeasure :=
      lintegral_congr fun b ↦ lintegral_lintegral_swap (by fun_prop)
    _ = _ := (hl'.lintegral_quadricIndex h_meas').symm

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [Fintype B] [Fintype κ] in
/-- Let T be hermitian and let e split κ into κ₂ and B so that the basis vectors indexed by B are
orthonormal and orthogonal to the others. Then T is block diagonal along e, with block 1 on B. -/
lemma submatrix_eq_fromBlocks_one_of_orthonormal [DecidableEq B] [DecidableEq κ] {κ₂ : Type}
    {T : Matrix κ κ A} (hT : Tᴴ = T) (e : κ₂ ⊕ B ≃ κ)
    (h_orth : ∀ (i : B) (k : κ), T (e (inr i)) k = (1 : Matrix κ κ A) (e (inr i)) k) :
    T.submatrix e e = fromBlocks (T.submatrix (e ∘ inl) (e ∘ inl)) 0 0 1 := by
  have h_col (k : κ) (i : B) : T k (e (inr i)) = star ((1 : Matrix κ κ A) (e (inr i)) k) := by
    rw [← hT, conjTranspose_apply]
    exact congrArg star (h_orth i k)
  ext (i | i) (j | j)
  · rfl
  · simp [h_col]
  · simpa using h_orth i (e (inl j))
  · simpa [Matrix.one_apply] using h_orth i (e (inr j))

/-- Let T be block diagonal along e, with blocks T₂ and 1. In the flat chart of the quadric of index
β of a hyperbolic plane plus T, the part z in the second block is free, and the rest is the flat
chart of the quadric of index β − (index of h(z, z)) of the plane plus T₂. -/
lemma flatChart_sumElim_comp_symm [DecidableEq B] [DecidableEq κ] {κ₂ : Type} [Fintype κ₂]
    [DecidableEq κ₂] {T : Matrix κ κ A} {T₂ : Matrix κ₂ κ₂ A} {e : κ₂ ⊕ B ≃ κ}
    (h_split : T.submatrix e e = fromBlocks T₂ 0 0 1) (β : skewAdjoint A) (t : A) (w : κ₂ → A)
    (z : B → A) (a : skewAdjoint A) :
    flatChart T β ((t, (w ⊕ᵥ z) ∘ e.symm), a) =
      (flatChart T₂ (β - quadricIndex (star z ⬝ᵥ (1 : Matrix B B A) *ᵥ z)) ((t, w), a) ⊕ᵥ z) ∘
        ((Equiv.sumAssoc (Fin 2) κ₂ B).trans (.sumCongr (.refl (Fin 2)) e)).symm := by
  have h_form : star ((w ⊕ᵥ z) ∘ e.symm) ⬝ᵥ T *ᵥ ((w ⊕ᵥ z) ∘ e.symm) =
      star w ⬝ᵥ T₂ *ᵥ w + star z ⬝ᵥ z := by
    refine (comp_equiv_symm_dotProduct (star (w ⊕ᵥ z)) _ e).trans ?_
    rw [← submatrix_mulVec_equiv, h_split]
    simp [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  have h_index : (quadricIndex (star z ⬝ᵥ z)).val = P.skewUnit * star z ⬝ᵥ z :=
    coe_quadricIndex (star_dotProduct z z).symm
  funext k
  obtain ⟨(i | i) | i, rfl⟩ :=
    ((Equiv.sumAssoc (Fin 2) κ₂ B).trans (.sumCongr (.refl _) e)).surjective k
  · simp [flatChart, h_form, h_index, mul_sub, sub_sub, add_comm]
  · simp [flatChart]
  · simp [flatChart]

/-- The volume in (z, (t, w), a) is carried to that in ((t, x), a), where x joins w and z along e
and a is skew. -/
lemma measurePreserving_join_coordinates {κ₂ : Type} [Fintype κ₂] (e : κ₂ ⊕ B ≃ κ) :
    MeasurePreserving
      (fun p : (B → A) × (A × (κ₂ → A)) × skewAdjoint A ↦
        ((p.2.1.1, (p.2.1.2 ⊕ᵥ p.1) ∘ e.symm), p.2.2))
      (volume.prod (volume.prod skewMeasure)) (volume.prod skewMeasure) :=
  ((((MeasurePreserving.id volume).prod (measurePreserving_sumElim_comp_symm e)).comp
    (volume_preserving_prodAssoc.comp measurePreserving_swap)).prod (.id skewMeasure)).comp
    ((measurePreserving_prodAssoc volume volume skewMeasure).symm _)

/-- Let the measures l(b) on A^B, for skew b, disintegrate the volume along x ↦ x*x, so l(b) is the
fibre measure on x*x = δ⁻¹b with δ the skew unit of the place, and let each give mass at most M to
the box of S (vectors with all coordinates in S). For a hermitian form T on A^κ, let `blk` inject B
into indices whose rows of T are those of the identity. Then `quadricMeasure T β`, the fibre measure
dv / dh(v, v) on the quadric h(v, v) = δ⁻¹β with h a hyperbolic plane plus T, is solved in this
block: it is the volume in the other coordinates times an s-finite kernel of block measures, each of
mass at most M on the box. -/
theorem IsDisintegration.isSolvedIn_quadricMeasure [DecidableEq B] [DecidableEq κ]
    {l : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l]
    (hl : IsDisintegration volume (1 : Matrix B B A) l)
    (h_mass : ∀ b : skewAdjoint A, l b (coordinateBox B S) ≤ M) {T : Matrix κ κ A} (hT : Tᴴ = T)
    {blk : B → κ} (h_inj : Injective blk)
    (h_orth : ∀ (i : B) (k : κ), T (blk i) k = (1 : Matrix κ κ A) (blk i) k) (β : skewAdjoint A) :
    IsSolvedIn (inr ∘ blk) (quadricMeasure T β) S M := by
  -- Split `T` as `T₂` plus the block. In `flatChart` the part `z` in the block is free, and the
  -- rest lies on a quadric of the plane plus `T₂`. Exchange the roles of the two parts.
  classical
  obtain ⟨κ₂, _, e, rfl⟩ := exists_equiv_comp_inr_eq h_inj
  let T₂ : Matrix κ₂ κ₂ A := T.submatrix (e ∘ inl) (e ∘ inl)
  have hT₂ : T₂ᴴ = T₂ := by rw [conjTranspose_submatrix, hT]
  have h_split : T.submatrix e e = fromBlocks T₂ 0 0 1 :=
    submatrix_eq_fromBlocks_one_of_orthonormal hT e h_orth
  let ε : (Fin 2 ⊕ κ₂) ⊕ B ≃ Fin 2 ⊕ κ := (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) e)
  let join (p : (Fin 2 ⊕ κ₂ → A) × (B → A)) : Fin 2 ⊕ κ → A := (p.1 ⊕ᵥ p.2) ∘ ε.symm
  have h_join : Measurable join := (measurePreserving_sumElim_comp_symm ε).measurable
  have h_chart (t : A) (w : κ₂ → A) (z : B → A) (a : skewAdjoint A) :
      flatChart T β ((t, (w ⊕ᵥ z) ∘ e.symm), a) =
        join (flatChart T₂ (β - quadricIndex (star z ⬝ᵥ 1 *ᵥ z)) ((t, w), a), z) :=
    flatChart_sumElim_comp_symm h_split β t w z a
  obtain ⟨q, _, hq⟩ : ∃ q : Kernel (skewAdjoint A) (Fin 2 ⊕ κ₂ → A), IsSFiniteKernel q ∧
      ∀ b : skewAdjoint A, q b = quadricMeasure T₂ b :=
    exists_kernel_eq_map (volume.prod skewMeasure) (measurable_flatChart (T := T₂))
  have h_dis : IsDisintegration volume (planeSumGram T₂) q := by
    rw [funext hq]
    exact isDisintegration_quadricMeasure hT₂
  let ζ : Kernel (Fin 2 ⊕ κ₂ → A) (B → A) :=
    l.comap (fun y ↦ β - quadricIndex (star y ⬝ᵥ planeSumGram T₂ *ᵥ y)) (by fun_prop)
  have h_map : (volume ⊗ₘ ζ).map join = quadricMeasure T β := by
    refine ext_of_lintegral _ fun f hf ↦ ?_
    -- Join `z` in the block and `w` outside it to one vector of A^κ.
    let coords (p : (B → A) × (A × (κ₂ → A)) × skewAdjoint A) : (A × (κ → A)) × skewAdjoint A :=
      ((p.2.1.1, (p.2.1.2 ⊕ᵥ p.1) ∘ e.symm), p.2.2)
    have h_coords : MeasurePreserving coords
        (volume.prod (volume.prod skewMeasure)) (volume.prod skewMeasure) :=
      measurePreserving_join_coordinates e
    have h_meas : Measurable fun x : (A × (κ → A)) × skewAdjoint A ↦ f (flatChart T β x) := by
      fun_prop
    calc
      ∫⁻ x, f x ∂(volume ⊗ₘ ζ).map join = ∫⁻ y, ∫⁻ z, f (join (y, z)) ∂ζ y ∂volume := by
        rw [lintegral_map hf h_join, lintegral_compProd (f := fun p ↦ f (join p)) (hf.comp h_join)]
      _ = ∫⁻ z, ∫⁻ y, f (join (y, z)) ∂q (β - quadricIndex (star z ⬝ᵥ 1 *ᵥ z)) ∂volume :=
        h_dis.lintegral_lintegral_comm hl β (hf.comp h_join)
      _ = ∫⁻ z, ∫⁻ x, f (flatChart T β (coords (z, x))) ∂volume.prod skewMeasure ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        rw [hq, lintegral_map (by fun_prop) (by fun_prop)]
        exact lintegral_congr fun ⟨⟨t, w⟩, a⟩ ↦ congrArg f (h_chart t w z a).symm
      _ = ∫⁻ x, f x ∂quadricMeasure T β := by
        have h_pullback : Measurable fun p ↦ f (flatChart T β (coords p)) :=
          h_meas.comp h_coords.measurable
        rw [← lintegral_prod _ h_pullback.aemeasurable, h_coords.lintegral_comp h_meas,
          lintegral_map hf (by fun_prop)]
  exact ⟨_, inferInstance, ε, ζ, rfl, inferInstance, ⟨h_join, h_map⟩, fun _ ↦ h_mass _⟩

end Place

end New.Floors
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FourierKernels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier kernels between solved measures

The measure theory, valid at any place, that bounds the kernel ψ(ξ ⟨v, y⟩), tested on measurable
integrable functions that vanish off a given set. The square norm of a function is the square of its
L² norm. A measure that is solved in a block has three kinds of coordinates: those of the block,
whose measures give bounded mass to a box; inner coordinates, in which Plancherel's inequality is
applied; and the remaining outer coordinates, which are estimated by the volume of a box.

* `New.Floors.Place.FourierSqNormLe`: the kernel ψ(ξ ⟨v, y⟩) multiplies square norms by at most a
  given constant. The bound passes to images of the measures.
* `New.Floors.Place.IsSolvedIn.setLIntegral_le`: a bound for the integral, over a box, of a function
  of the inner coordinates by its integral in those coordinates alone.
* `New.Floors.Place.IsSolvedIn.fourierSqNormLe`: the bound for the kernel between two measures that
  are solved in two disjoint blocks.

Notions from other files:
* `New.Floors.Place`: a place A, with its character ψ, its modulus |·| = `modulus` and the constant
  c = `kernelBound` of Plancherel's inequality.
* `New.Floors.Place.IsSolvedIn`: a measure on A^κ is the volume in the coordinates off a block times
  a family of measures in the coordinates of the block, each of mass at most M on a box.
* `New.Floors.coordinateBox`: the box of a set R, that is, the vectors with all coordinates in R.

## Relation to the literature
Standard consequences of Fubini's theorem and the inequalities of Cauchy–Schwarz and Plancherel.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Sum _root_.Set.Sum

/-- Cauchy–Schwarz on the support: if g vanishes off S, then the square of its integral is at most
μ(S) times the integral of its square over S. -/
lemma enorm_integral_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℂ} {S : Set Y}
    (hg_meas : AEStronglyMeasurable g μ) (hg_supp : ∀ y : Y, g y ≠ 0 → y ∈ S) :
    ‖∫ y : Y, g y ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ y : Y in S, ‖g y‖ₑ ^ 2 ∂μ := by
  have h_supp : Function.support (fun y : Y ↦ ‖g y‖ₑ) ⊆ S :=
    fun y hy ↦ hg_supp y (enorm_ne_zero.1 hy)
  have h_cs : (∫⁻ y : Y in S, ‖g y‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ _ : Y in S, 1 ∂μ) * ∫⁻ y : Y in S, ‖g y‖ₑ ^ 2 ∂μ :=
    sq_lintegral_le aemeasurable_const (hg_meas.enorm.pow_const 2).restrict
      fun y : Y ↦ (one_mul (‖g y‖ₑ ^ 2)).ge
  grw [enorm_integral_le_lintegral_enorm, ← setLIntegral_eq_of_support_subset h_supp, h_cs,
    setLIntegral_one]

section Fibres

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {ν : Measure W} {ζ : Kernel W Z}
  [SFinite ν] [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞}

/-- Let each measure ζ(w) give mass at most M to V. The integral over B × V of a function of the
first variable is at most M times its integral over B. -/
lemma setLIntegral_comp_fst_le {B : Set W} {F : W → ℝ≥0∞} (hB : MeasurableSet B)
    (hV : MeasurableSet V) (h_fibre : ∀ w : W, ζ w V ≤ M) (hF : Measurable F) :
    ∫⁻ p : W × Z in B ×ˢ V, F p.1 ∂ν ⊗ₘ ζ ≤ M * ∫⁻ w : W in B, F w ∂ν := by
  rw [Measure.setLIntegral_compProd (by fun_prop) hB hV, ← lintegral_const_mul M hF]
  refine lintegral_mono fun w ↦ ?_
  grw [← h_fibre w, mul_comm]
  exact (setLIntegral_const V (F w)).le

/-- Cauchy–Schwarz in the fibres. Let each measure ζ(w) give mass at most M to V, and let f vanish
unless its second variable lies in V. Integration over the fibres multiplies the square norm of f by
at most M. -/
lemma lintegral_enorm_integral_kernel_sq_le {f : W × Z → ℂ} (hf : Measurable f)
    (h_supp : ∀ p : W × Z, f p ≠ 0 → p.2 ∈ V) (h_fibre : ∀ w : W, ζ w V ≤ M) :
    ∫⁻ w : W, ‖∫ z : Z, f (w, z) ∂ζ w‖ₑ ^ 2 ∂ν ≤ M * ∫⁻ p : W × Z, ‖f p‖ₑ ^ 2 ∂ν ⊗ₘ ζ := by
  rw [Measure.lintegral_compProd (by fun_prop),
    ← lintegral_const_mul M (Measurable.lintegral_kernel_prod_right (by fun_prop))]
  refine lintegral_mono fun w ↦ ?_
  have h_cs : ‖∫ z : Z, f (w, z) ∂ζ w‖ₑ ^ 2 ≤
      ζ w V * ∫⁻ z : Z in V, ‖f (w, z)‖ₑ ^ 2 ∂ζ w :=
    enorm_integral_sq_le (hf.comp measurable_prodMk_left).aestronglyMeasurable
      fun z ↦ h_supp (w, z)
  grw [h_cs, h_fibre w, setLIntegral_le_lintegral]

/-- The integral over the fibres of an integrable function is integrable. -/
lemma integrable_integral_kernel {f : W × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (ν ⊗ₘ ζ)) : Integrable (fun w : W ↦ ∫ z : Z, f (w, z) ∂ζ w) ν := by
  obtain ⟨-, h_norm⟩ :=
    (Measure.integrable_compProd_iff hf_int.aestronglyMeasurable).1 hf_int
  exact h_norm.mono' hf_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
    (.of_forall fun _ ↦ norm_integral_le_integral_norm _)

/-- Cauchy–Schwarz in the first of three variables (y, w, z). If f vanishes unless y lies in S, then
the square of its integral is at most μ(S) times the integral over y of the square of its integral
over w and z. -/
lemma enorm_integral_prod_compProd_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {η : Kernel (Y × W) Z} [IsSFiniteKernel η] {f : (Y × W) × Z → ℂ} {S : Set Y}
    (hf_meas : Measurable f) (hf_int : Integrable f ((μ.prod ν) ⊗ₘ η))
    (h_supp : ∀ p : (Y × W) × Z, f p ≠ 0 → p.1.1 ∈ S) :
    ‖∫ p : (Y × W) × Z, f p ∂(μ.prod ν) ⊗ₘ η‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : W, ∫ z : Z, f ((y, w), z) ∂η (y, w) ∂ν‖ₑ ^ 2 ∂μ := by
  have h_fibre : Integrable (fun q : Y × W ↦ ∫ z : Z, f (q, z) ∂η q) (μ.prod ν) :=
    integrable_integral_kernel hf_meas hf_int
  have h_supp' (y : Y) (hy : ∫ w : W, ∫ z : Z, f ((y, w), z) ∂η (y, w) ∂ν ≠ 0) : y ∈ S := by
    obtain ⟨w, hw⟩ := exists_ne_zero_of_integral_ne_zero hy
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hw
    exact h_supp ((y, w), z) hz
  rw [Measure.integral_compProd hf_int, integral_prod _ h_fibre]
  grw [enorm_integral_sq_le h_fibre.integral_prod_left.aestronglyMeasurable h_supp',
    setLIntegral_le_lintegral]

end Fibres

namespace Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {κ n : Type} [Fintype κ] [Fintype n] {J : Matrix κ κ A} {ξ : A} {ρ' ρ : Measure (κ → A)}
  {S' S : Set (κ → A)} {C : ℝ≥0∞}

/-- The kernel ψ(ξ ⟨v, y⟩), with ψ the character of the place and ⟨v, y⟩ = v* J y, multiplies
square norms by at most C from the functions on (S, ρ) to the functions on (S', ρ'). It is tested on
the measurable integrable functions φ that vanish off S. -/
def FourierSqNormLe (J : Matrix κ κ A) (ξ : A) (ρ' ρ : Measure (κ → A)) (S' S : Set (κ → A))
    (C : ℝ≥0∞) : Prop :=
  ∀ φ : (κ → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y : κ → A, φ y ≠ 0 → y ∈ S) →
    ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
      C * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ

/-- The constant may be enlarged. -/
lemma FourierSqNormLe.mono {C' : ℝ≥0∞} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hC : C ≤ C') :
    FourierSqNormLe J ξ ρ' ρ S' S C' := by
  intro φ hφ_meas hφ_int hφ_supp
  grw [h φ hφ_meas hφ_int hφ_supp, hC]

/-- A bound for the kernel (`FourierSqNormLe`) passes to the images of the two measures under maps
f', f with ξ₁ ⟨f' v, f y⟩ = ξ ⟨v, y⟩ for all v, y; the two products are formed with J₁ and J. It
holds on all sets U', U, with U' measurable, whose preimages lie in S', S. -/
lemma FourierSqNormLe.map {J₁ : Matrix n n A} {ξ₁ : A} {f' f : (κ → A) → n → A}
    {U' U : Set (n → A)} (h : FourierSqNormLe J ξ ρ' ρ S' S C) (hf' : Measurable f')
    (hf : Measurable f)
    (h_phase : ∀ v y : κ → A, ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ f y = ξ * star v ⬝ᵥ J *ᵥ y)
    (hU' : MeasurableSet U') (h_sub' : ∀ v : κ → A, f' v ∈ U' → v ∈ S')
    (h_sub : ∀ y : κ → A, f y ∈ U → y ∈ S) :
    FourierSqNormLe J₁ ξ₁ (ρ'.map f') (ρ.map f) U' U C := by
  intro φ hφ_meas hφ_int hφ_supp
  have h_transform (v : κ → A) :
      ∫ y : n → A, ψ (ξ₁ * star (f' v) ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f =
        ∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ := by
    rw [integral_map hf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [h_phase]
  calc ∫⁻ v : n → A in U', ‖∫ y : n → A, ψ (ξ₁ * star v ⬝ᵥ J₁ *ᵥ y) * φ y ∂ρ.map f‖ₑ ^ 2
        ∂ρ'.map f'
      ≤ ∫⁻ v : κ → A in S', ‖∫ y : κ → A, ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ (f y) ∂ρ‖ₑ ^ 2 ∂ρ' := by
        grw [restrict_map hf' hU', lintegral_map_le _ f']
        simp only [h_transform]
        exact lintegral_mono_set h_sub'
    _ ≤ C * ∫⁻ y : κ → A, ‖φ (f y)‖ₑ ^ 2 ∂ρ :=
        h (φ ∘ f) (hφ_meas.comp hf) (hφ_int.comp_measurable hf)
          fun y hy ↦ h_sub y (hφ_supp (f y) hy)
    _ = C * ∫⁻ y : n → A, ‖φ y‖ₑ ^ 2 ∂ρ.map f := by rw [lintegral_map (by fun_prop) hf]

variable {ι B B' : Type} [Fintype ι] [Fintype B'] {blk : B → κ} {blk' : B' → κ}
  {inner : ι → κ} {R R' : Set A} {M M' : ℝ≥0∞}

omit [Fintype κ] [Fintype n] in
/-- Multiplication by a value of ψ preserves the absolute value. -/
lemma enorm_psi_mul (x : A) (z : ℂ) : ‖P.ψ x * z‖ₑ = ‖z‖ₑ := by
  simp [← ofReal_norm (P.ψ x), norm_psi]

/-- Plancherel's inequality in the second of two variables: the partial Fourier transform multiplies
square norms by at most (c / |ξ|)^(card ι), where c = `kernelBound` and |·| = `modulus`. -/
lemma lintegral_lintegral_fourier_le [DecidableEq ι] {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [SFinite μ] (ξ : Aˣ) {g : Y × (ι → A) → ℂ} (hg_meas : Measurable g)
    (hg_int : Integrable g (μ.prod volume)) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * g (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι * ∫⁻ q : Y × (ι → A), ‖g q‖ₑ ^ 2 ∂μ.prod volume := by
  have h_meas : Measurable fun q : (ι → A) × Y ↦
      ‖∫ w : ι → A, P.ψ (ξ * star q.1 ⬝ᵥ w) * g (q.2, w)‖ₑ ^ 2 :=
    (StronglyMeasurable.integral_prod_right
      (Measurable.stronglyMeasurable (by fun_prop))).measurable.enorm.pow_const 2
  rw [lintegral_lintegral_swap h_meas.aemeasurable, lintegral_prod _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae (hg_int.prod_right_ae.mono fun y hy ↦ ?_)
  exact plancherel_inequality ξ hy (by fun_prop)

/-- Plancherel's inequality in w, after Cauchy–Schwarz in z. Let each measure ζ(y, w) give mass at
most M to V, and let f(y, w, z) vanish unless z lies in V. The partial Fourier transform in w of the
integral of f over z has square norm at most (c / |ξ|)^(card ι) M times that of f. Here ψ is the
character of the place, c = `kernelBound` and |·| = `modulus`. -/
lemma lintegral_lintegral_fourier_integral_kernel_le [DecidableEq ι] {Y Z : Type}
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞} (ξ : Aˣ)
    {f : (Y × (ι → A)) × Z → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f ((μ.prod volume) ⊗ₘ ζ))
    (h_supp : ∀ p : (Y × (ι → A)) × Z, f p ≠ 0 → p.2 ∈ V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) :
    ∫⁻ w' : ι → A, ∫⁻ y : Y,
        ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) * ∫ z : Z, f ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.kernelBound / P.modulus ξ) ^ card ι *
        (M * ∫⁻ p : (Y × (ι → A)) × Z, ‖f p‖ₑ ^ 2 ∂(μ.prod volume) ⊗ₘ ζ) := by
  grw [lintegral_lintegral_fourier_le ξ
      hf_meas.stronglyMeasurable.integral_kernel_prod_right'.measurable
      (integrable_integral_kernel hf_meas hf_int),
    lintegral_enorm_integral_kernel_sq_le hf_meas h_supp h_fibre]

/-- The vector with outer coordinates p.1.1, inner coordinates p.1.2 and coordinates p.2 in the
block, along a bijection e of indices. -/
def blockChart {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (p : ((η → A) × (ι → A)) × (B → A)) : κ → A :=
  ((p.1.1 ⊕ᵥ p.1.2) ⊕ᵥ p.2) ∘ e.symm

omit [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] P [Fintype κ] [Fintype ι]
  in
/-- A vector lies in the box of R exactly when its three parts do. -/
lemma preimage_blockChart_coordinateBox {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ) (R : Set A) :
    blockChart e ⁻¹' coordinateBox κ R =
      (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R := by
  ext p
  simp [blockChart, e.surjective.forall]

omit [CommRing A] [StarRing A] [TopologicalSpace A] P in
/-- The box of a measurable set is measurable. -/
lemma measurableSet_coordinateBox (κ : Type) [Fintype κ] (hR : MeasurableSet R) :
    MeasurableSet (coordinateBox κ R) :=
  (MeasurableSet.univ_pi fun _ : κ ↦ hR).congr (Set.ext fun x ↦ by simp)

omit [CommRing A] [StarRing A] [TopologicalSpace A] P [Fintype κ] in
/-- If T(y, w, z) ≤ K H(y, w), the integral of H(y, w) over all w is at most D, and each measure
ζ(y, w) gives mass at most M to V, then the integral of T over (S × U) × V is at most K M D μ(S). -/
lemma setLIntegral_le_of_le_comp_fst {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [SFinite (volume : Measure (ι → A))] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {S : Set Y} {U : Set (ι → A)} {V : Set Z}
    {M K D : ℝ≥0∞} {T : (Y × (ι → A)) × Z → ℝ≥0∞} {H : Y × (ι → A) → ℝ≥0∞}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h_fibre : ∀ q : Y × (ι → A), ζ q V ≤ M) (hH : Measurable H)
    (hT : ∀ p : (Y × (ι → A)) × Z, T p ≤ K * H p.1)
    (hD : ∀ y : Y, ∫⁻ w : ι → A, H (y, w) ≤ D) :
    ∫⁻ p : (Y × (ι → A)) × Z in (S ×ˢ U) ×ˢ V, T p ∂(μ.prod volume) ⊗ₘ ζ ≤
      K * (M * (D * μ S)) := by
  calc _ ≤ K * (M * ∫⁻ q : Y × (ι → A) in S ×ˢ univ, H q ∂μ.prod volume) := by
        grw [lintegral_mono hT, lintegral_const_mul _ (by fun_prop),
          setLIntegral_comp_fst_le (hS.prod hU) hV h_fibre hH,
          lintegral_mono_set (prod_mono_right (subset_univ U))]
    _ ≤ K * (M * (D * μ S)) := by
        grw [← prod_restrict, restrict_univ, lintegral_prod _ (by fun_prop), lintegral_mono hD,
          setLIntegral_const]

omit [Fintype n] in
/-- The square of the transform of φ is a measurable function of its variable v. -/
lemma measurable_enorm_integral_fourier_sq [SFinite ρ] {φ : (κ → A) → ℂ} (hφ : Measurable φ)
    (J : Matrix κ κ A) (ξ : A) :
    Measurable fun v : κ → A ↦ ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 :=
  (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable (by fun_prop))).measurable.enorm.pow_const 2

omit [Fintype κ] in
/-- The square norm in y of the partial Fourier transform in w of the integral over z of a
measurable f(y', y, w, z) is a measurable function of y' and w'. -/
lemma measurable_lintegral_fourier_integral_kernel {Y Y' Z : Type} [MeasurableSpace Y]
    [MeasurableSpace Y'] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] (ξ : A) {f : Y' → (Y × (ι → A)) × Z → ℂ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun q' : Y' × (ι → A) ↦ ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) *
      ∫ z : Z, f q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  let g (y' : Y') (q : Y × (ι → A)) : ℂ := ∫ z : Z, f y' (q, z) ∂ζ q
  have hg : Measurable (Function.uncurry g) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := ζ.prodMkLeft Y')
      (f := fun r z ↦ f r.1 (r.2, z)) (Measurable.stronglyMeasurable (by fun_prop))).measurable
  change Measurable fun q' : Y' × (ι → A) ↦
    ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) * g q'.1 (y, w)‖ₑ ^ 2 ∂μ
  refine Measurable.lintegral_prod_right (Measurable.pow_const (Measurable.enorm ?_) 2)
  exact (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable (by fun_prop))).measurable

/-- Cauchy–Schwarz in the outer coordinates. Let a chart x(y, w, z) carry (μ × volume) ⊗ ζ to ρ, let
φ(x(y, w, z)) vanish unless y lies in S, and let the product v* J x(y, w, z) be b(y) + w'*w +
a(y, w, z). The square of the transform of φ at v is at most μ(S) times the square norm in y of the
partial Fourier transform at w' of the integral of ψ(ξ a) φ(x) over z. -/
lemma enorm_integral_fourier_sq_le {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} [SFinite μ] {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ]
    {x : (Y × (ι → A)) × Z → κ → A}
    (h_chart : MeasurePreserving x ((μ.prod volume) ⊗ₘ ζ) ρ) {φ : (κ → A) → ℂ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ ρ) {S : Set Y}
    (h_supp : ∀ p : (Y × (ι → A)) × Z, φ (x p) ≠ 0 → p.1.1 ∈ S) (ξ : A) (v : κ → A)
    (w' : ι → A) {b : Y → A} {a : (Y × (ι → A)) × Z → A}
    (h_phase : ∀ p : (Y × (ι → A)) × Z,
      star v ⬝ᵥ J *ᵥ x p = b p.1.1 + (star w' ⬝ᵥ p.1.2 + a p)) :
    ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2 ≤
      μ S * ∫⁻ y : Y, ‖∫ w : ι → A, P.ψ (ξ * star w' ⬝ᵥ w) *
        ∫ z : Z, P.ψ (ξ * a ((y, w), z)) * φ (x ((y, w), z)) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  have h_meas : Measurable x := h_chart.measurable
  let term (p : (Y × (ι → A)) × Z) : ℂ := P.ψ (ξ * star v ⬝ᵥ J *ᵥ x p) * φ (x p)
  have h_int : Integrable term ((μ.prod volume) ⊗ₘ ζ) :=
    (h_chart.integrable_comp_of_integrable hφ_int).bdd_mul (c := 1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_psi])
  rw [← h_chart.map_eq, integral_map h_meas.aemeasurable (by fun_prop)]
  grw [enorm_integral_prod_compProd_sq_le (by fun_prop) h_int
    fun p hp ↦ h_supp p (right_ne_zero_of_mul hp)]
  simp only [term, h_phase, mul_add, AddChar.map_add_eq_mul, mul_assoc, integral_const_mul,
    enorm_psi_mul, le_refl]

omit [TopologicalSpace A] [MeasureSpace A] [StarRing A] P [Fintype κ] [Fintype ι] [Fintype B'] in
/-- Indices given by an injective map that avoids the inner coordinates and the block of the chart
are outer coordinates. -/
lemma exists_inl_inl_eq_of_injective {η : Type} (e : (η ⊕ ι) ⊕ B ≃ κ)
    (h_inj : Function.Injective ((e ∘ inl ∘ inr) ⊕ᵥ (blk' ⊕ᵥ (e ∘ inr)))) (i : B') :
    ∃ k : η, e (inl (inl k)) = blk' i := by
  obtain ⟨(k | k) | k, hk⟩ := e.surjective (blk' i)
  · exact ⟨k, hk⟩
  · have h_eq : (inl k : ι ⊕ (B' ⊕ B)) = inr (inl i) := h_inj hk
    exact absurd h_eq inl_ne_inr
  · have h_eq : (inr (inr k) : ι ⊕ (B' ⊕ B)) = inr (inl i) := h_inj hk
    exact absurd (inr_injective h_eq) inr_ne_inl

omit [TopologicalSpace A] [MeasureSpace A] P in
/-- The product v* J y for v = `blockChart e' p'` and y = `blockChart e p`, two charts with the same
inner indices, where the rows of J at these indices and at the block of v are those of the identity
matrix and `out` locates that block among the outer indices of y. In a triple, p.1.1 is outer, p.1.2
inner and p.2 in the block. The product is that of the block of v with outer coordinates of y, plus
that of the inner coordinates, plus the term of the outer coordinates of v. -/
lemma star_blockChart_dotProduct_mulVec [DecidableEq κ] {η η' : Type} [Fintype η']
    (e : (η ⊕ ι) ⊕ B ≃ κ) (e' : (η' ⊕ ι) ⊕ B' ≃ κ) {J : Matrix κ κ A} {out : B' → η}
    (h_inner : e' ∘ inl ∘ inr = e ∘ inl ∘ inr)
    (h_out : ∀ i : B', e (inl (inl (out i))) = e' (inr i))
    (h_orth : ∀ (i : ι ⊕ B') (k : κ), J (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k =
      (1 : Matrix κ κ A) (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) k)
    (p' : ((η' → A) × (ι → A)) × (B' → A)) (p : ((η → A) × (ι → A)) × (B → A)) :
    star (blockChart e' p') ⬝ᵥ J *ᵥ blockChart e p =
      star p'.2 ⬝ᵥ p.1.1 ∘ out + (star p'.1.2 ⬝ᵥ p.1.2 +
        star p'.1.1 ⬝ᵥ (J *ᵥ blockChart e p) ∘ e' ∘ inl ∘ inl) := by
  have h_row (i : ι ⊕ B') (x : κ → A) :
      (J *ᵥ x) (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) = x (((e ∘ inl ∘ inr) ⊕ᵥ (e' ∘ inr)) i) := by
    simp only [mulVec, dotProduct, h_orth i]
    exact congrFun (one_mulVec x) _
  have h_inner_entry (i : ι) : (J *ᵥ blockChart e p) (e' (inl (inr i))) = p.1.2 i := by
    have h_index : e' (inl (inr i)) = e (inl (inr i)) := congrFun h_inner i
    have h_eq : (J *ᵥ blockChart e p) (e (inl (inr i))) = blockChart e p (e (inl (inr i))) :=
      h_row (inl i) _
    rw [h_index, h_eq]
    simp [blockChart]
  have h_block_entry (i : B') : (J *ᵥ blockChart e p) (e' (inr i)) = p.1.1 (out i) := by
    have h_eq : (J *ᵥ blockChart e p) (e' (inr i)) = blockChart e p (e' (inr i)) :=
      h_row (inr i) _
    rw [h_eq, ← h_out]
    simp [blockChart]
  rw [dotProduct, ← e'.sum_comp]
  simp [blockChart.eq_def e', dotProduct, h_inner_entry, h_block_entry, add_comm]

variable [Fintype B]

/-- Let ρ be solved in a block, that is, let it be the volume in the free coordinates times measures
of mass at most M on the box of R in the block, and let inner coordinates off the block be given.
The free coordinates split into the inner ones and the rest, the outer ones. In `blockChart`, ρ is
the volume in the outer and the inner coordinates times such measures. -/
lemma IsSolvedIn.exists_blockChart (h : IsSolvedIn blk ρ R M)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) :
    ∃ (η : Type) (_ : Fintype η) (e : (η ⊕ ι) ⊕ B ≃ κ)
      (ζ : Kernel ((η → A) × (ι → A)) (B → A)) (_ : IsSFiniteKernel ζ),
      e ∘ inl ∘ inr = inner ∧ e ∘ inr = blk ∧ card η = card κ - card ι - card B ∧
      MeasurePreserving (blockChart e) ((volume.prod volume) ⊗ₘ ζ) ρ ∧
      ∀ q : (η → A) × (ι → A), ζ q (coordinateBox B R) ≤ M := by
  classical
  obtain ⟨η₀, _, e₀, ζ, rfl, _, h_chart, h_mass⟩ := h
  -- Each inner index is a free index `j i`, and `f` lists the free indices.
  have h_free (i : ι) : ∃ k : η₀, e₀ (inl k) = inner i := by
    obtain ⟨k | k, hk⟩ := e₀.surjective (inner i)
    · exact ⟨k, hk⟩
    · have h_eq : (inr k : ι ⊕ B) = inl i := h_inj hk
      exact absurd h_eq inr_ne_inl
  choose j hj using h_free
  have hj_inj : Function.Injective j := fun i i' h_eq ↦ by
    have h_eq' : inner i = inner i' := by rw [← hj, ← hj, h_eq]
    have h_index : (inl i : ι ⊕ B) = inl i' := h_inj h_eq'
    exact inl_injective h_index
  obtain ⟨η, _, f, rfl⟩ := exists_equiv_comp_inr_eq hj_inj
  let e : (η ⊕ ι) ⊕ B ≃ κ := (f.sumCongr (.refl B)).trans e₀
  let join (q : (η → A) × (ι → A)) : η₀ → A := (q.1 ⊕ᵥ q.2) ∘ f.symm
  have h_join : MeasurePreserving join (volume.prod volume) volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : η ⊕ ι ↦ A) f.symm).symm _).comp
      measurePreserving_sumElim
  have h_base : MeasurePreserving (Prod.map join id)
      ((volume.prod volume) ⊗ₘ ζ.comap join h_join.measurable) (volume ⊗ₘ ζ) := by
    refine ⟨h_join.measurable.prodMap measurable_id, ext_of_lintegral _ fun F hF ↦ ?_⟩
    have h_meas : Measurable join := h_join.measurable
    rw [lintegral_map hF (by fun_prop), Measure.lintegral_compProd (by fun_prop),
      Measure.lintegral_compProd hF,
      ← h_join.lintegral_comp hF.lintegral_kernel_prod_right']
    simp only [Kernel.comap_apply, Prod.map_apply, id_eq]
  refine ⟨η, inferInstance, e, ζ.comap join h_join.measurable, inferInstance, funext hj, rfl, ?_,
    ?_, fun q ↦ h_mass (join q)⟩
  · rw [← card_congr e, card_sum, card_sum]
    lia
  · suffices h_eq : blockChart e =
        (fun p ↦ (p.1 ⊕ᵥ p.2) ∘ e₀.symm) ∘ Prod.map join id by
      rw [h_eq]
      exact h_chart.comp h_base
    ext p k
    obtain ⟨k | k, rfl⟩ := e₀.surjective k
    · simp [blockChart, e, join]
    · simp [blockChart, e, join]

/-- Let ρ be solved in a block with fibres of mass at most M on the box of R, that is, let it be the
volume in the coordinates off the block times such measures in the block. For a function G of inner
coordinates off the block, the integral over the box of R is at most the volume of the box in the
outer coordinates, times M, times the integral of G over the box in A^ι. -/
theorem IsSolvedIn.setLIntegral_le (h : IsSolvedIn blk ρ R M) (hR : MeasurableSet R)
    (h_inj : Function.Injective (inner ⊕ᵥ blk)) {G : (ι → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ inner) ∂ρ ≤
      volume R ^ (card κ - card ι - card B) * M * ∫⁻ w : ι → A in coordinateBox ι R, G w := by
  obtain ⟨η, _, e, ζ, _, rfl, rfl, h_card, h_chart, h_mass⟩ := h.exists_blockChart h_inj
  calc ∫⁻ x : κ → A in coordinateBox κ R, G (x ∘ e ∘ inl ∘ inr) ∂ρ
    _ = ∫⁻ p : ((η → A) × (ι → A)) × (B → A) in
          (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R, G p.1.2
          ∂(volume.prod volume) ⊗ₘ ζ := by
      rw [← h_chart.setLIntegral_comp_preimage (measurableSet_coordinateBox κ hR) (by fun_prop),
        preimage_blockChart_coordinateBox]
      simp [blockChart, Function.comp_def]
    _ ≤ M * ∫⁻ q : (η → A) × (ι → A) in coordinateBox η R ×ˢ coordinateBox ι R, G q.2
          ∂volume.prod volume :=
      setLIntegral_comp_fst_le (F := fun q : (η → A) × (ι → A) ↦ G q.2)
        ((measurableSet_coordinateBox η hR).prod (measurableSet_coordinateBox ι hR))
        (measurableSet_coordinateBox B hR) h_mass (by fun_prop)
    _ = volume R ^ (card κ - card ι - card B) * M *
          ∫⁻ w : ι → A in coordinateBox ι R, G w := by
      rw [← prod_restrict, lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, restrict_apply_univ, volume_coordinateBox, h_card]
      ring

/-- Let ρ be solved in the block `blk`, meaning it is the volume in the other coordinates times an
s-finite kernel of block measures, each of mass at most M on the box of R (vectors with all
coordinates in R). Let ρ' be solved likewise in `blk'` with M' and a measurable R', and let the
inner coordinates and both blocks be pairwise disjoint. If the rows of J at the inner indices and at
`blk'` are those of the identity, then for a unit ξ the kernel ψ(ξ v* J y), with ψ the character of
the place, multiplies square norms from the box of R with ρ to the box of R' with ρ' by at most
(c / |ξ|) per inner coordinate (c = `kernelBound`, |·| = `modulus`), times M, M' and the volume of R
(resp. R') raised to the number of coordinates outside the inner ones and `blk` (resp. `blk'`). -/
theorem IsSolvedIn.fourierSqNormLe [DecidableEq ι] [DecidableEq κ] (h' : IsSolvedIn blk' ρ' R' M')
    (h : IsSolvedIn blk ρ R M) (hR' : MeasurableSet R')
    (h_inj : Function.Injective (inner ⊕ᵥ (blk' ⊕ᵥ blk))) {J : Matrix κ κ A}
    (h_orth : ∀ (i : ι ⊕ B') (k : κ),
      J ((inner ⊕ᵥ blk') i) k = (1 : Matrix κ κ A) ((inner ⊕ᵥ blk') i) k) (ξ : Aˣ) :
    FourierSqNormLe J ξ ρ' ρ (coordinateBox κ R') (coordinateBox κ R)
      (volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
        (P.kernelBound / P.modulus ξ) ^ card ι) := by
  -- As the blocks are disjoint and the rows of J at the block of `v` are those of the identity, the
  -- fibre variables of `v` and of `y` are not paired. So the kernel is a Fourier kernel in the
  -- inner coordinates times phases, and Cauchy–Schwarz handles the rest.
  intro φ hφ_meas hφ_int hφ_supp
  have h_inj' : Function.Injective (inner ⊕ᵥ blk') := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.2 ⟨Function.injective_id, inl_injective⟩)
  obtain ⟨η', _, e', ζ', _, h_inner', rfl, h_card', h_chart', h_mass'⟩ :=
    h'.exists_blockChart h_inj'
  have h_inj_blk : Function.Injective (inner ⊕ᵥ blk) := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.2 ⟨Function.injective_id, inr_injective⟩)
  obtain ⟨η, _, e, ζ, _, rfl, rfl, h_card, h_chart, h_mass⟩ := h.exists_blockChart h_inj_blk
  -- The block of `v` consists of outer coordinates of `y`.
  have h_outer : ∀ i : B', ∃ k : η, e (inl (inl k)) = e' (inr i) :=
    exists_inl_inl_eq_of_injective e h_inj
  choose out h_out using h_outer
  -- With the outer coordinates `y'` of `v` fixed, their term `a y'` of the product is a function
  -- of `y`. The term of the block of `v` involves only the outer coordinates of `y`.
  let a (y' : η' → A) (p : ((η → A) × (ι → A)) × (B → A)) : A :=
    star y' ⬝ᵥ (J *ᵥ blockChart e p) ∘ e' ∘ inl ∘ inl
  -- `f y'` is φ times that phase, and `H` the square norm, in the outer coordinates of `y`, of the
  -- Fourier transform in the inner ones of the integral of `f y'` over the block of `y`.
  let f (y' : η' → A) (p : ((η → A) × (ι → A)) × (B → A)) : ℂ :=
    P.ψ (ξ * a y' p) * φ (blockChart e p)
  let H (q' : (η' → A) × (ι → A)) : ℝ≥0∞ := ∫⁻ y : η → A,
    ‖∫ w : ι → A, P.ψ (ξ * star q'.2 ⬝ᵥ w) * ∫ z : B → A, f q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2
  let c : ℝ≥0∞ := (P.kernelBound / P.modulus ξ) ^ card ι
  let T (v : κ → A) : ℝ≥0∞ := ‖∫ y : κ → A, P.ψ (ξ * star v ⬝ᵥ J *ᵥ y) * φ y ∂ρ‖ₑ ^ 2
  have h_chart_meas : Measurable (blockChart e) := h_chart.measurable
  have h_box (p : ((η → A) × (ι → A)) × (B → A)) (hp : φ (blockChart e p) ≠ 0) :
      p ∈ (coordinateBox η R ×ˢ coordinateBox ι R) ×ˢ coordinateBox B R :=
    (preimage_blockChart_coordinateBox e R).subset (hφ_supp _ hp)
  have hH_meas : Measurable H :=
    measurable_lintegral_fourier_integral_kernel (ξ : A) (f := f) (by fun_prop)
  have h_schwarz (p' : ((η' → A) × (ι → A)) × (B' → A)) :
      T (blockChart e' p') ≤ volume (coordinateBox η R) * H p'.1 :=
    enorm_integral_fourier_sq_le h_chart hφ_meas hφ_int (fun p hp ↦ (mem_prod.1 (h_box p hp).1).1)
      ξ (blockChart e' p') _ (b := fun y : η → A ↦ star p'.2 ⬝ᵥ y ∘ out)
      (star_blockChart_dotProduct_mulVec e e' h_inner' h_out h_orth p')
  -- Plancherel's inequality in the inner coordinates, Cauchy–Schwarz in the block of `y`.
  have h_plancherel (y' : η' → A) :
      ∫⁻ w' : ι → A, H (y', w') ≤ c * (M * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ) := by
    have hf_int : Integrable (f y') ((volume.prod volume) ⊗ₘ ζ) :=
      (h_chart.integrable_comp_of_integrable hφ_int).bdd_mul (c := 1)
        (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_psi])
    have h_supp (p : ((η → A) × (ι → A)) × (B → A)) (hp : f y' p ≠ 0) :
        p.2 ∈ coordinateBox B R := by
      obtain ⟨-, h_mem⟩ := h_box p (right_ne_zero_of_mul hp)
      exact h_mem
    grw [lintegral_lintegral_fourier_integral_kernel_le ξ (by fun_prop) hf_int h_supp h_mass,
      ← h_chart.lintegral_comp (by fun_prop)]
    simp only [f, c, enorm_psi_mul, le_refl]
  have : SFinite ρ := by
    rw [← h_chart.map_eq]
    infer_instance
  have h_transform : Measurable T := measurable_enorm_integral_fourier_sq hφ_meas J ξ
  calc ∫⁻ v : κ → A in coordinateBox κ R', T v ∂ρ'
    _ = ∫⁻ p' : ((η' → A) × (ι → A)) × (B' → A) in
          (coordinateBox η' R' ×ˢ coordinateBox ι R') ×ˢ coordinateBox B' R',
          T (blockChart e' p') ∂(volume.prod volume) ⊗ₘ ζ' := by
      rw [← h_chart'.setLIntegral_comp_preimage (measurableSet_coordinateBox κ hR') h_transform,
        preimage_blockChart_coordinateBox]
    _ ≤ volume (coordinateBox η R) * (M' * (c * (M * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ) *
          volume (coordinateBox η' R'))) :=
      setLIntegral_le_of_le_comp_fst (measurableSet_coordinateBox η' hR')
        (measurableSet_coordinateBox ι hR') (measurableSet_coordinateBox B' hR') h_mass' hH_meas
        h_schwarz h_plancherel
    _ = volume R' ^ (card κ - card ι - card B') * M' * (volume R ^ (card κ - card ι - card B) * M) *
          c * ∫⁻ y : κ → A, ‖φ y‖ₑ ^ 2 ∂ρ := by
      rw [volume_coordinateBox, volume_coordinateBox, h_card, h_card']
      ring

end Place

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Maximal compact subgroup, block diagonal matrices and equivariance of minors

For signs `ε`, let `J = New.signMatrix ε`. `New.USign ε` is the unitary group of `J`,
`New.maxCompactU ε` is its subgroup of unitary matrices, `New.blockDiagAlg ε` is the algebra of
matrices that commute with `J`, and `New.blockDiagPart ε x` is the block diagonal part of `x`.

## Main definitions and results

* `New.mem_blockDiagAlg`, `New.blockDiagPart_eq`: `New.blockDiagAlg ε` consists of the block
  diagonal matrices, and `New.blockDiagPart ε x` is `(x + J * x * J) / 2`.
* `New.mem_maxCompactU`: an element of the group is unitary exactly when it is block diagonal.
* `New.fderiv_eq_on_blockDiagAlg`: a complex derivative at `1` is determined on `New.blockDiagAlg ε`
  by the derivatives along one-parameter subgroups of `New.maxCompactU ε`.
* `New.IsKDominant.weightMinors_mul_borel`, `New.IsKDominant.weightMinors_oppBorel_mul`: let `o` be
  an injective order, `w` dominant within each block of `ε` (`New.IsKDominant`), `x` invertible and
  `b` invertible and block diagonal (`New.blockDiagAlg ε`). Multiplying `x` on the right by an upper
  triangular `b`, or on the left by a lower triangular `b`, multiplies `weightMinors w x` by
  `diagChar w b`.

Notions from other files:
* `New.weightMinors w g`: the coefficient of a highest vector of weight `w`, that is the product
  over all integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, each factor with `t ≤ 0`
  divided by `det g`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

/-!
## Holomorphic functions of a weight and products of minors

`New.IsHolOfWeight ε o u F` says that `F`, a function of a family of elements of `U(diag ε)` indexed
by `Φ`, extends analytically to the products `h * b` with `b` invertible and triangular for the
order `o` (`New.IsBorelMatrix`) and block diagonal for optional signs `ε'` (by default `1`, which
imposes no condition). The extension is `F h` times `∏ τ, New.diagChar (u τ) (b τ)`, where
`New.diagChar w b = ∏ i, b i i ^ w i`.
-/

section MinorEquivariance

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o w : n → ℤ}

attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

/-- A finite linear combination with complex coefficients of functions holomorphic of weight `u` for
the order `o` is holomorphic of weight `u`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is
analytic at every product `g * b`, with each `b τ` invertible and upper triangular for `o`, block
diagonal for optional signs `ε'` (by default `1`, no condition), and equals
`(∏ τ, diagChar (u τ) (b τ)) * F g` there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.sum {Φ : Type} [Fintype Φ] {u : Φ → n → ℤ} {ι : Type*} {T : Finset ι}
    {f : ι → (Φ → USign ε) → ℂ} (c : ι → ℂ)
    (hf : ∀ i : ι, IsHolOfWeight ε o u (f i)) :
    IsHolOfWeight ε o u fun g : Φ → USign ε ↦ ∑ i ∈ T, c i * f i g := by
  -- the same linear combination of the extensions `f' i` of the `f i` is an extension
  choose f' hf' using hf
  refine ⟨∑ i ∈ T, c i • f' i, fun g b hb_borel hb_mem ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_sum T fun i _ ↦ (hf' i g b hb_borel hb_mem).left.const_smul
  · simp [Finset.sum_apply, (hf' _ g b hb_borel hb_mem).right, mul_sum, mul_left_comm]

end MinorEquivariance

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.ResidueSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of residues at simple real poles

This file computes sums of residues of rational functions whose denominator has simple real roots.
Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i`. The residue of `F / p`
at `x i` is `F (x i) / p' (x i)`. This file also determines the sign of `p' (x i)` when the roots
are ordered.

## Main definitions and results

* `New.DiscreteSeries.sum_eval_div_eval_derivative_nodal` and
  `sum_eval_div_sub_mul_eval_derivative_nodal`: two sums of residues at simple poles.
* `New.DiscreteSeries.eval_derivative_nodal`: the derivative of `nodal univ x`, the monic
  polynomial with roots `x j`, at the root `x i` is the product of the `x i - x j` over `j ≠ i`.

## Relation to the literature

The residue sums rest on Lagrange interpolation.
-/

noncomputable section

section LagrangeWeights

open _root_.GRHReadable.Finset _root_.Finset _root_.Polynomial _root_.Lagrange

namespace New.DiscreteSeries

section Residues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {F : ℝ[X]}

/-- The derivative of `nodal univ x`, the monic polynomial with roots `x j`, at the root `x i` is
the product of the `x i - x j` over `j ≠ i`. -/
lemma eval_derivative_nodal (x : ι → ℝ) (i : ι) :
    (derivative (nodal univ x)).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal]

/-- Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i` and let `F` be
monic of smaller degree. The residues `F (x i) / p' (x i)` of `F / p` add up to `1` if
`deg F + 1 = deg p` and to `0` otherwise. -/
theorem sum_eval_div_eval_derivative_nodal (hx : Function.Injective x) (hF : F.Monic)
    (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / (derivative (nodal univ x)).eval (x i) =
      if F.natDegree + 1 = Fintype.card ι then 1 else 0 := by
  -- By Lagrange's formula the sum is the coefficient of `F` in degree `deg p - 1`.
  simp_rw [eval_derivative_nodal]
  rw [← coeff_eq_sum hx.injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree)), card_univ]
  split_ifs with h_top
  · rw [← h_top, Nat.add_sub_cancel, hF.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by lia)

/-- Let `p = nodal univ x` have the distinct roots `x i`, let `deg F < deg p` and let `c` not be a
root. The residues of `F / ((t - c) p)` at the roots of `p` add up to minus the residue
`F (c) / p (c)` at the only other pole. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Function.Injective x) {c : ℝ}
    (hc : ∀ i : ι, c ≠ x i) (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / ((x i - c) * (derivative (nodal univ x)).eval (x i)) =
      -(F.eval c / (nodal univ x).eval c) := by
  -- This is the barycentric form of Lagrange's formula for `F (c)`.
  have h_value : F.eval c = (nodal univ x).eval c *
      ∑ i : ι, nodalWeight univ x i * (c - x i)⁻¹ * F.eval (x i) := by
    rw [← eval_interpolate_not_at_node _ fun i _ ↦ hc i,
      ← eq_interpolate hx.injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree))]
  rw [h_value, mul_div_cancel_left₀ _ (eval_nodal_not_at_node fun i _ ↦ hc i), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  grind [nodalWeight_eq_eval_derivative_nodal (mem_univ i)]

end Residues

section Signs

variable {M : ℕ} {x : Fin M → ℝ}

lemma prod_erase_eq_prod_Ioi_mul_prod_Iio (f : Fin M → ℝ) (i : Fin M) :
    ∏ j ∈ univ.erase i, f j = (∏ j ∈ Ioi i, f j) * ∏ j ∈ Iio i, f j := by
  rw [← prod_disjUnion (disjoint_Ioi_Iio i), Ioi_disjUnion_Iio, compl_singleton]

/-- For decreasing roots `x 0 > x 1 > …` of `p = nodal univ x` the number `p' (x i)` has the sign
`(-1) ^ i`. -/
lemma derivative_nodal_sign_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  -- The factors `x i - x j` with `j < i` are negative, and those with `j > i` are positive.
  have h_split : (-1) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
    rw [prod_erase_eq_prod_Ioi_mul_prod_Iio, ← Fin.card_Iio, mul_left_comm, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h_split]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For increasing roots `x 0 < … < x (M - 1)` of `p = nodal univ x` the number `p' (x i)` has the
sign `(-1) ^ (M - 1 - i)`. -/
lemma derivative_nodal_sign_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  -- The factors `x i - x j` with `j > i` are negative, and those with `j < i` are positive.
  have h_split : (-1) ^ (M - 1 - (i : ℕ)) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
    rw [prod_erase_eq_prod_Ioi_mul_prod_Iio, ← Fin.card_Ioi, ← mul_assoc, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h_split]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

end Signs

end New.DiscreteSeries

end LagrangeWeights

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatricesNearIdentity
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matrices near the identity: Jacobi's formula and norm estimates

This file collects known facts on complex matrices near the identity.
It proves Jacobi's formula for the derivative of the determinant at the identity and
`det (exp M) = exp (tr M)`.
Estimates in the Hilbert–Schmidt norm, which is the norm of all matrices in this file, control the
inverse and the logarithm of `1 + X` and the exponential of `X`.
The logarithm of an element of `USign ε` near `1` lies in the Lie algebra.
A matrix at distance less than `1` from the identity is accretive.

## Main definitions and results

* `New.hasDerivAt_det_of_eq_one`: along a differentiable curve of complex matrices through the
  identity, the derivative of the determinant there is the trace of the velocity.
* `New.DiscreteSeries.logOneAdd` and `exp_logOneAdd`: the logarithm of `1 + X` for `‖X‖ ≤ 1 / 2`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix with entries `ε i = ±1`, and `USign ε` is its unitary group.
* `unitaryLie J` is the space of matrices `X` with `Xᴴ * J + J * X = 0`.
* `entryMask r X` keeps the entries `(i, j)` of `X` with `r i j` and replaces the others by `0`.
* A matrix `A` is accretive (`A.IsAccretive`) if `A + Aᴴ` is positive definite.
-/

noncomputable section

/-! ## Jacobi's formula for the derivative of the determinant -/

/-!
## Matrices near the identity in the Hilbert–Schmidt norm

The main results are the bound `‖tr (X Y)‖ ≤ ‖X‖ ‖Y‖`, invariance under unitary left factors, the
inverse of `1 + X` for small `X`, the formula `det (exp M) = exp (tr M)`, and the logarithm of
`1 + X`, written as the integral of `(1 + s X)⁻¹ X` over `[0, 1]`. The logarithm of an element of
`USign ε` near `1` lies in the Lie algebra, and a matrix at distance less than `1` from the identity
is accretive.
-/

section FrobeniusNormTools

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.Frobenius _root_.Complex _root_.intervalIntegral _root_.ComplexConjugate _root_.MatrixOrder _root_.WithLp

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {P X Y : Matrix n n ℂ} {ρ : ℝ}

/-- If `X` has Hilbert–Schmidt norm at most `1`, then `exp X` is within `2 * ‖X‖` of `1`. -/
lemma norm_exp_sub_one_le (hX : ‖X‖ ≤ 1) : ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
  -- Compare the series `∑ X ^ (i + 1) / (i + 1)!` with the series of `exp ‖X‖ - 1`.
  have h_matrix : HasSum (fun i : ℕ ↦ ((i + 1).factorial : ℝ)⁻¹ • X ^ (i + 1))
      (NormedSpace.exp X - 1) := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have h_real : HasSum (fun i : ℕ ↦ ((i + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (i + 1))
      (Real.exp ‖X‖ - 1) := by
    simpa [← Real.exp_eq_exp_ℝ] using
      (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖)
  calc ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := h_matrix.norm_le_of_bounded h_real fun i ↦ by
        grw [norm_smul_of_nonneg (by positivity), norm_pow_le' X i.succ_pos]
    _ ≤ 2 * ‖X‖ := by grw [le_abs_self (_ - 1), Real.abs_exp_sub_one_le (by simpa), abs_norm]

end New.DiscreteSeries

end FrobeniusNormTools

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The adelic Weil representation on 𝒮(V) and its theta functional

The adelic Heisenberg datum β = `New.adelicHeisenberg E s` on `𝔸 ^ n`, with vacuum function e =
`New.vacuumFn`, splits into a real and a finite part. The data of the adelic Weil representation
(measure, multiplier Δ and action of the adelic unitary group `New.G E s`) are built as products of
the real and the finite data. For a hermitian space with a point `V` (`New.Space`), the space
`New.𝒮 V`, whose vectors are also called data, is the model `Model (adelicHeisenberg E s)`. It
carries the Heisenberg operators `New.Space.ϱ` (`ρ x` or `heisenbergOp x` on the model), the Weil
representation `New.Space.ω`, the inner product `New.Space.dataInner` (`⟨·, ·⟩`, conjugate linear on
the left) and the vacuum `New.Space.vacElem`. A theta functional is a bounded functional on the
model that is invariant under the rational vectors `New.Space.ratVectors` and normalised;
`New.Space.θ` is a definite choice of one. A vector `f : 𝒮 V` applied to `x` is its theta function
θ(ϱ(x) f), not the integrable function `f.1 x = ⟨ϱ(x) vac, f⟩`.

## Main definitions and results

* `New.adelicSum`: multiplication by the idele `New.WeilData.scaleIdele` identifies complex
  coordinates, indexed by pairs (infinite place, index), times finite adelic vectors with `𝔸 ^ n`.
  The bicharacter and `New.vacuumFn` become products of those of `New.Fock.realHeisenberg` and
  `New.stdLattice.finHeisenberg` (`New.Heisenberg.OrthogonalSum`). This scaling turns the adelic
  Gaussian into the standard one (`New.WeilData.conj_scaleIdele_mul`).
* `New.adelicAction`: the adelic unitary group `New.G` acts on `𝔸 ^ n` by matrices, keeping the
  bicharacter and the measure, and `Δ` satisfies the identity of `New.Heisenberg.MultiplierAction`
  with trivial cocycle.
* `New.Space.omega_rho`, `New.Space.dataInner_omega`, `New.Space.dataInner_vacElem_omega_vacElem`:
  `ω g` takes `ϱ x` to `ϱ (g x)`, keeps the inner product, and has overlap `(conj (Δ g))⁻¹` with the
  vacuum.
* `New.Space.exists_isThetaFunctional`, `New.Space.IsThetaFunctional.eq_smul`: a theta functional
  exists, and every invariant functional is a multiple of it.
* `New.Space.dataInner_eq_quotMean`, `New.Space.hasSum_dataInner`: the inner product as a mean of
  theta functions, and the product of two theta values as a sum of inner products.

Notions from other files:
* `New.adelicHeisenberg`: the Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ
  h(y,x)), h being the standard hermitian form of signs s and ȷ = −ȷ̄ the element `j` of the Weil
  data.
* `New.Heisenberg.OrthogonalSum`: an isomorphism W₁ × W₂ ≃ W along which the bicharacter and the
  vacuum function of W are the products of those of W₁ and W₂.
* `New.Heisenberg.MultiplierAction`: an action of a group on W that keeps β and the measure, with a
  multiplier Δ that satisfies the cocycle identity of the Weil representation.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.vecAtPoint` sends
  y in E^n to the adelic vector x⁻¹y.
* `New.Heisenberg.IsVacuum.Model`: the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y),
  as a type.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

/-! ## The adelic Heisenberg datum as sum of its real and finite parts -/

/-!
## Multiplier, vacuum measure and action of the adelic unitary group

* `New.weilMultiplier`: the multiplier `Δ`, the product of the real ones `New.Fock.realMultiplier`
  and the finite one `New.finMultiplier`.
* `New.vacuumMeasure`, `New.isVacuum_vacuumFn`: a Haar measure on `𝔸 ^ n` for which
  `New.vacuumFn` is a vacuum.
* `New.adelicAction`: the action of `New.G E s` by matrices, with multiplier `Δ`.
-/

section AdelicAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.U _root_.NumberField _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

set_option synthInstance.maxSize 999

/-- The multiplier of `g⁻¹` is the complex conjugate of the multiplier of `g`. -/
lemma weilMultiplier_inv : weilMultiplier g⁻¹ = starRingEnd ℂ (weilMultiplier g) :=
  adelicAction.Δ_inv g

end AdelicAction

end New

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`New.Space.isDualFamily_beta_sq`).
-/

/-!
## The theta functional of a space

* `New.lineTheta`, `New.exists_isThetaFunctional_signedSpace`: a theta functional of the standard
  space whose values on translates of the vacuum are products of rank one values; this fixes its
  phase.
-/

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`, used here). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-! ## First facts on tame local characters -/

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype

attribute [local instance low] Fintype.ofFinite

-- `Type _` lets each declaration fix the universe of `F`: some need `Type`, others stay general.
variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p]

open scoped _root_.Classical in
/-- Dividing by `invOnUnits χ x` multiplies by `χ x` if `x` is a unit of `O`; otherwise it is a
division by zero, which gives zero. -/
lemma div_invOnUnits (χ : MulChar F ℂ) (γ : ℂ) (x : F) :
    γ / invOnUnits χ x = if IsIntegralUnit x then γ * χ x else 0 := by
  rw [invOnUnits]
  split_ifs <;> simp

open scoped _root_.Classical in
/-- For an integral frame A with blocks K, I, L and a function G on `a × (p ⊕ n)` matrices, the
function of an `a × m` matrix x equal to G(x·(K I)) if x has entries in O and 0 otherwise. -/
noncomputable def IntegralFrame.stdDatum (A : IntegralFrame F m n p) (G : Matrix a (p ⊕ n) F → ℂ)
    (x : Matrix a m F) : ℂ :=
  if IsIntMatrix O x then G (x * A.K.fromCols A.I) else 0

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.StationaryPosition
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.GlModule.IsCompactPrimitive _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The stationary position

For weights `μ` and `μ'` on opposite sides of `0`, with alternating signs on each side, there is a
position `(v, i₀)` in which `μ` moves each vector `v_j` to `v_{j + 1}` for `j < j₀`, where
`j₀ = d + 1` is the number of vectors, and `i₀` compresses `μ` to `μ'`
(`IsSteep.exists_isStationary`). The weight `μ` is realized as multiplication by `t` on
polynomials, and the form as a sum of residues.

Throughout, `p = nodal univ μ` and `q = nodal univ μ'` are the monic polynomials with the roots
`μ i` and `μ' j`, and `q_j = nodal (univ.erase j) μ'` is `q / (t - μ' j)`. The roots are indexed
from `0`, the vectors `v₁, …, v_{j₀}` from `1`. The vector `polyVec μ μ' F` is written `[F]`, and
`alternatingSignForm x y` is written `⟨x, y⟩`.

Notions from other files:

* `l.lowestKType`: the highest weight of the lowest `K`-type for the doubled Harish-Chandra
  parameter `l = 2 λ : HCParam ε`, a vector of integers; `intDiagonal` turns it into a diagonal
  matrix.
* `IsSteep l B e`: on `X` the signs `ε` are `+1` and that weight is `0`; on `Fin L` the signs
  are `+, -, …` and the weight decreases strictly in `[-3 B, -B]`.
* `IsPosition ε η d v i₀`: the ranks differ by `2 d + 1`, the columns of `v` are independent, their
  products vanish except that the last column has norm `±1`, and `i₀` is an isometry into their
  orthogonal complement.
* `signMatrix ε` is the diagonal matrix of the signs `ε`, and `formAdjoint ε η A` is the adjoint
  `A†` for the hermitian forms with the signs `ε` and `η`.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.Lagrange

namespace New.DiscreteSeries

section Polynomials

open _root_.Polynomial

variable {L L' d : ℕ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ} {D : ℝ}

/-- The reals `μ 0 > μ 1 > …`, the roots of `p = nodal univ μ`, lie below the reals
`μ' 0 < μ' 1 < …`, the roots of `q = nodal univ μ'`. -/
structure AreOppositeNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) : Prop where
  /-- The roots of `p` decrease. -/
  strictAnti : StrictAnti μ
  /-- The roots of `q` increase. -/
  strictMono : StrictMono μ'
  /-- Each root of `p` is below each root of `q`. -/
  lt (i : Fin L) (j : Fin L') : μ i < μ' j

/-- The vector `[F]` of a real polynomial `F`, with the coordinates
`F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, where `p` and `q` are the monic polynomials with the roots
`μ i` and `μ' j`. -/
def polyVec (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (F : ℝ[X]) (i : Fin L) : ℝ :=
  F.eval (μ i) / √|(derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)|

/-- The factor `|p (μ' j) / q' (μ' j)| ^ (1 / 2)`, where `p` and `q` are the monic polynomials with
the roots `μ i` and `μ' j`. It is chosen to normalize the vector `[q / (t - μ' j)]`. -/
def isometryScale (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (j : Fin L') : ℝ :=
  √|(nodal univ μ).eval (μ' j) / (derivative (nodal univ μ')).eval (μ' j)|

/-- The bilinear form `x₀ y₀ - x₁ y₁ + …` with the alternating signs `+, -, …` on real vectors. -/
def alternatingSignForm (x y : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (-1) ^ (i : ℕ) * (x i * y i)

lemma mul_polyVec (F : ℝ[X]) (i : Fin L) : μ i * polyVec μ μ' F i = polyVec μ μ' (X * F) i := by
  rw [polyVec, polyVec, eval_mul, eval_X, mul_div_assoc]

lemma pow_mul_polyVec (F : ℝ[X]) (a : ℕ) (i : Fin L) :
    μ i ^ a * polyVec μ μ' F i = polyVec μ μ' (X ^ a * F) i := by
  simp [polyVec, mul_div_assoc]

/-- The value of `∏ k, (t - μ' k)` at `a` is `a - μ' j` times the value of the product over
`k ≠ j`. -/
lemma eval_nodal_eq_mul_erase (j : Fin L') (a : ℝ) :
    (nodal univ μ').eval a = (a - μ' j) * (nodal (univ.erase j) μ').eval a := by
  simp [nodal_eq_mul_nodal_erase (mem_univ j)]

/-- Let `q = nodal univ μ'` and `q_j = q / (t - μ' j)`, and write `[F] = polyVec μ μ' F`. Then
`μ [q_j] = μ' j [q_j] + [q]` entrywise, since `t q_j = μ' j q_j + q`. -/
lemma mul_polyVec_erase (j : Fin L') (i : Fin L) :
    μ i * polyVec μ μ' (nodal (univ.erase j) μ') i =
      μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i + polyVec μ μ' (nodal univ μ') i := by
  rw [polyVec, polyVec, eval_nodal_eq_mul_erase j]
  ring

namespace AreOppositeNodes

/-- As each `μ i` lies below the `L'` roots of `q = ∏ (t - μ' j)`, the number `q (μ i)` has the
sign `(-1) ^ L'`. -/
lemma neg_one_pow_mul_eval_nodal_pos (h : AreOppositeNodes μ μ') (i : Fin L) :
    0 < (-1) ^ L' * (nodal univ μ').eval (μ i) := by
  have h_neg : (-1) ^ L' * (nodal univ μ').eval (μ i) = ∏ j : Fin L', (μ' j - μ i) := by
    simp_rw [eval_nodal, ← neg_sub (μ i), prod_neg, card_fin]
  rw [h_neg]
  exact prod_pos fun j _ ↦ sub_pos.2 (h.lt i j)

lemma eval_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) : (nodal univ μ').eval (μ i) ≠ 0 :=
  right_ne_zero_of_mul (h.neg_one_pow_mul_eval_nodal_pos i).ne'

/-- If each `μ i` lies below each `μ' j`, then `nodal univ μ = ∏ i, (t - μ i)` takes a positive
value at each `μ' j`. -/
lemma eval_nodal_pos (h : AreOppositeNodes μ μ') (j : Fin L') : 0 < (nodal univ μ).eval (μ' j) := by
  simpa [eval_nodal] using prod_pos fun i (_ : i ∈ univ) ↦ sub_pos.2 (h.lt i j)

/-- For opposite nodes no entry of the vector `[q] = polyVec μ μ' q` of `q = ∏ (t - μ' j)` is zero:
it is `q (μ i)` divided by `|p' (μ i) q (μ i)| ^ (1 / 2)`, where `p = ∏ (t - μ i)`. -/
lemma polyVec_nodal_ne_zero (h : AreOppositeNodes μ μ') (i : Fin L) :
    polyVec μ μ' (nodal univ μ') i ≠ 0 := by
  have h_deriv : (derivative (nodal univ μ)).eval (μ i) ≠ 0 :=
    right_ne_zero_of_mul (derivative_nodal_sign_of_strictAnti h.strictAnti i).ne'
  simp [polyVec, h_deriv, h.eval_nodal_ne_zero i]

/-- Let the decreasing reals `μ i`, the roots of `p = nodal univ μ`, lie below the `L'` increasing
roots `μ' j` of `q = nodal univ μ'`. Here `polyVec μ μ' F` is the vector with the entries
`F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the alternating sum
`∑ i, (-1) ^ i x i y i`. For the vectors of `F₁` and `F₂` it is `(-1) ^ L'` times the sum of the
residues of `F₁ F₂ / (p q)` at the roots of `p`. -/
lemma alternatingSignForm_polyVec (h : AreOppositeNodes μ μ') (F₁ F₂ : ℝ[X]) :
    alternatingSignForm (polyVec μ μ' F₁) (polyVec μ μ' F₂) =
      (-1) ^ L' * ∑ i : Fin L, (F₁ * F₂).eval (μ i) /
        ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) := by
  rw [alternatingSignForm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  -- The sign of `w = p' (μ i) q (μ i)` is `(-1) ^ i (-1) ^ L'`.
  set w : ℝ := (derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i) with hw
  have h_sign : 0 < (-1) ^ (i : ℕ) * (-1) ^ L' * w := by
    rw [hw, mul_mul_mul_comm]
    exact mul_pos (derivative_nodal_sign_of_strictAnti h.strictAnti i)
      (h.neg_one_pow_mul_eval_nodal_pos i)
  have h_abs : |w| = (-1) ^ (i : ℕ) * (-1) ^ L' * w := by
    simpa [abs_mul] using abs_of_pos h_sign
  have hw_ne : w ≠ 0 := right_ne_zero_of_mul h_sign.ne'
  calc
    (-1) ^ (i : ℕ) * (polyVec μ μ' F₁ i * polyVec μ μ' F₂ i)
        = (-1) ^ (i : ℕ) * ((F₁ * F₂).eval (μ i) / |w|) := by
      rw [polyVec, polyVec, ← hw, div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg w), eval_mul]
    _ = (-1) ^ L' * ((F₁ * F₂).eval (μ i) / w) := by
      rw [h_abs]
      field_simp
      simp [← pow_mul]

/-- Let the decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots `μ' j`
of `q = nodal univ μ'`. Here `polyVec μ μ' G` is the vector with the entries
`G (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the alternating sum
`∑ i, (-1) ^ i x i y i`. For the vectors of `F` and `t ^ a q` it is `(-1) ^ L'` times the sum of
the residues of `t ^ a F / p`. -/
lemma alternatingSignForm_polyVec_X_pow_mul (h : AreOppositeNodes μ μ') (F : ℝ[X]) (a : ℕ) :
    alternatingSignForm (polyVec μ μ' F) (polyVec μ μ' (X ^ a * nodal univ μ')) =
      (-1) ^ L' *
        ∑ i : Fin L, (X ^ a * F).eval (μ i) / (derivative (nodal univ μ)).eval (μ i) := by
  have h_quotient (i : Fin L) : (F * (X ^ a * nodal univ μ')).eval (μ i) /
      ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) =
      (X ^ a * F).eval (μ i) / (derivative (nodal univ μ)).eval (μ i) := by
    rw [← mul_assoc, eval_mul, mul_div_mul_right _ _ (h.eval_nodal_ne_zero i), mul_comm F]
  simp_rw [h.alternatingSignForm_polyVec, h_quotient]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`. Here `polyVec μ μ' F` is the vector with
the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and `alternatingSignForm x y` is the
alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `t ^ a q` and `t ^ b q` with
`a + b ≤ 2 d` it is `(-1) ^ L'` if `a + b = 2 d` and `0` otherwise. -/
lemma alternatingSignForm_polyVec_X_pow_mul_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) {a b : ℕ} (hab : a + b ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (X ^ a * nodal univ μ'))
      (polyVec μ μ' (X ^ b * nodal univ μ')) =
      if a + b = 2 * d then (-1) ^ L' else 0 := by
  have h_degree : (X ^ (b + a) * nodal univ μ').natDegree = b + a + L' := by
    simp [(monic_X_pow _).natDegree_mul nodal_monic]
  have h_lt : (X ^ (b + a) * nodal univ μ').natDegree < Fintype.card (Fin L) := by
    rw [h_degree, Fintype.card_fin]
    lia
  have h_top : b + a + L' + 1 = L ↔ a + b = 2 * d := by lia
  rw [h.alternatingSignForm_polyVec_X_pow_mul, ← mul_assoc, ← pow_add,
    sum_eval_div_eval_derivative_nodal h.strictAnti.injective ((monic_X_pow _).mul nodal_monic)
      h_lt, h_degree]
  simp [h_top]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. Here
`polyVec μ μ' F` is the vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and
`alternatingSignForm x y` is the alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `q_j`
and `t ^ a q` with `a ≤ 2 d` it is `0`: the residues of `t ^ a q_j / p` add up to `0`, as the
numerator has degree below `L - 1`. -/
lemma alternatingSignForm_polyVec_erase_X_pow_mul (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (j : Fin L') {a : ℕ} (ha : a ≤ 2 * d) :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (X ^ a * nodal univ μ')) =
      0 := by
  have hL' : 0 < L' := j.pos
  have h_degree : (X ^ a * nodal (univ.erase j) μ').natDegree = a + (L' - 1) := by
    simp [(monic_X_pow _).natDegree_mul nodal_monic]
  have h_lt : (X ^ a * nodal (univ.erase j) μ').natDegree < Fintype.card (Fin L) := by
    rw [h_degree, Fintype.card_fin]
    lia
  have h_not_top : a + (L' - 1) + 1 ≠ L := by lia
  rw [h.alternatingSignForm_polyVec_X_pow_mul,
    sum_eval_div_eval_derivative_nodal h.strictAnti.injective ((monic_X_pow _).mul nodal_monic)
      h_lt, h_degree]
  simp [h_not_top]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. Here
`polyVec μ μ' F` is the vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`, and
`alternatingSignForm x y` is the alternating sum `∑ i, (-1) ^ i x i y i`. For the vectors of `q_j`
and `q_j'` it is `0` if `j ≠ j'`, and `(-1) ^ (L' + 1) q' (μ' j) / p (μ' j)` if `j = j'`: the
quotient `q_j / ((t - μ' j') p)` has a pole besides the roots of `p` only when `j = j'`. -/
lemma alternatingSignForm_polyVec_nodal_erase (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
      (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then
        (-1) ^ (L' + 1) * ((derivative (nodal univ μ')).eval (μ' j) / (nodal univ μ).eval (μ' j))
      else 0 := by
  have h_quotient (i : Fin L) : (nodal (univ.erase j) μ' * nodal (univ.erase j') μ').eval (μ i) /
      ((derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i)) =
      (nodal (univ.erase j) μ').eval (μ i) /
        ((μ i - μ' j') * (derivative (nodal univ μ)).eval (μ i)) := by
    rw [eval_mul, eval_nodal_eq_mul_erase j', ← mul_assoc,
      mul_div_mul_right _ _ (eval_nodal_not_at_node fun k _ ↦ (h.lt i k).ne), mul_comm]
  have h_degree : (nodal (univ.erase j) μ').natDegree < Fintype.card (Fin L) := by
    rw [natDegree_nodal, card_erase_of_mem (mem_univ j), card_fin, Fintype.card_fin]
    lia
  simp_rw [h.alternatingSignForm_polyVec, h_quotient]
  rw [sum_eval_div_sub_mul_eval_derivative_nodal h.strictAnti.injective (fun i ↦ (h.lt i j').ne')
    h_degree]
  split_ifs with hj
  · simp [← hj, eval_nodal_derivative_eval_node_eq, pow_succ]
  · simp [eval_nodal_at_node (mem_erase_of_ne_of_mem (Ne.symm hj) (mem_univ j'))]

/-- Let the `L` decreasing roots `μ i` of `p = nodal univ μ` lie below the `L'` increasing roots
`μ' j` of `q = nodal univ μ'`, where `L = L' + 2 d + 1`, and let `q_j = q / (t - μ' j)`. The vectors
of the `q_j`, each scaled by `isometryScale μ μ' j = |p (μ' j) / q' (μ' j)| ^ (1 / 2)`, are
orthogonal for `alternatingSignForm`, and the vector of index `j` has the norm `(-1) ^ j`. -/
lemma isometryScale_mul_alternatingSignForm (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (j j' : Fin L') :
    isometryScale μ μ' j * isometryScale μ μ' j' *
      alternatingSignForm (polyVec μ μ' (nodal (univ.erase j) μ'))
        (polyVec μ μ' (nodal (univ.erase j') μ')) =
      if j = j' then (-1) ^ (j : ℕ) else 0 := by
  rw [h.alternatingSignForm_polyVec_nodal_erase hL]
  obtain hj | rfl := ne_or_eq j j'
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  -- `P = p (μ' j)` is positive and `Q = q' (μ' j)` has the sign `(-1) ^ (L' - 1 - j)`.
  set P : ℝ := (nodal univ μ).eval (μ' j) with hP
  set Q : ℝ := (derivative (nodal univ μ')).eval (μ' j) with hQ

  have hP_pos : 0 < P := h.eval_nodal_pos j
  have hQ_sign : 0 < (-1) ^ (L' - 1 - (j : ℕ)) * Q :=
    derivative_nodal_sign_of_strictMono h.strictMono j
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hQ_sign.ne'
  have hQ_abs : |Q| = (-1) ^ (L' - 1 - (j : ℕ)) * Q := by
    simpa [abs_mul] using abs_of_pos hQ_sign
  have h_scale : isometryScale μ μ' j * isometryScale μ μ' j =
      P / ((-1) ^ (L' - 1 - (j : ℕ)) * Q) := by
    rw [isometryScale, ← hP, ← hQ, Real.mul_self_sqrt (abs_nonneg _), abs_div, abs_of_pos hP_pos,
      hQ_abs]
  have h_parity : (-1 : ℝ) ^ (L' + 1) = (-1) ^ (L' - 1 - (j : ℕ)) * (-1) ^ (j : ℕ) := by
    rw [show L' + 1 = L' - 1 - (j : ℕ) + (j : ℕ) + 2 by lia, pow_add, neg_one_sq, mul_one, pow_add]
  rw [ite_eq_left rfl, ite_eq_left rfl, h_scale, h_parity]
  field_simp

end AreOppositeNodes

/-- Any two of the reals `μ i` and `μ' j`, the roots of `p = nodal univ μ` and `q = nodal univ μ'`,
differ by at least `1`, and each `μ i` is within `D ≥ 1` of `0` and of every `μ' j`. -/
structure AreSeparatedNodes (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (D : ℝ) : Prop where
  /-- The bound is at least `1`. -/
  one_le : 1 ≤ D
  /-- Two roots of `p` differ by at least `1`. -/
  pairwise_left : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|
  /-- Two roots of `q` differ by at least `1`. -/
  pairwise_right : Pairwise fun i j : Fin L' ↦ 1 ≤ |μ' i - μ' j|
  /-- A root of `p` and a root of `q` differ by at least `1`. -/
  one_le_abs_sub (i : Fin L) (j : Fin L') : 1 ≤ |μ i - μ' j|
  /-- A root of `p` and a root of `q` differ by at most `D`. -/
  abs_sub_le (i : Fin L) (j : Fin L') : |μ i - μ' j| ≤ D
  /-- The roots of `p` have modulus at most `D`. -/
  abs_le (i : Fin L) : |μ i| ≤ D

/-- If the roots `μ i` of `p = ∏ (t - μ i)` differ by at least `1`, then `|p' (μ i)| ≥ 1`, as
`p' (μ i)` is the product of the differences `μ i - μ j` over `j ≠ i`. -/
lemma one_le_abs_derivative_nodal (hμ : Pairwise fun i j : Fin L ↦ 1 ≤ |μ i - μ j|) (i : Fin L) :
    1 ≤ |(derivative (nodal univ μ)).eval (μ i)| := by
  simpa [eval_derivative_nodal, abs_prod] using
    Finset.one_le_prod fun j (hj : j ∈ univ.erase i) ↦ hμ (ne_of_mem_erase hj).symm

/-- If `a` is within `D ≥ 1` of each of the `L` nodes `μ i`, the value at `a` of
`nodal s μ = ∏ i ∈ s, (t - μ i)` has modulus at most `D ^ L`. -/
lemma abs_eval_nodal_le {s : Finset (Fin L)} {a : ℝ} (hD : 1 ≤ D)
    (ha : ∀ i : Fin L, |a - μ i| ≤ D) : |(nodal s μ).eval a| ≤ D ^ L := by
  rw [eval_nodal, abs_prod]
  calc
    ∏ i ∈ s, |a - μ i| ≤ ∏ i ∈ s, D := prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ha i
    _ = D ^ #s := prod_const D
    _ ≤ D ^ L := pow_le_pow_right₀ hD (card_finset_fin_le s)

namespace AreSeparatedNodes

/-- Let `AreSeparatedNodes μ μ' D` hold: any two of the reals `μ i` and `μ' j` differ by at least
`1`, and each `μ i` is within `D ≥ 1` of `0` and of every `μ' j`. Let `p = nodal univ μ` and
`q = nodal univ μ'`. If `|G (μ i)| ≤ |q (μ i)|`, the square of the entry
`F (μ i) G (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of `polyVec μ μ' (F * G)` is at most
`F (μ i) ^ 2 |G (μ i)|`, as `|p' (μ i)| ≥ 1`. -/
lemma polyVec_sq_le (h : AreSeparatedNodes μ μ' D) {F G : ℝ[X]} {i : Fin L}
    (hG : |G.eval (μ i)| ≤ |(nodal univ μ').eval (μ i)|) :
    polyVec μ μ' (F * G) i ^ 2 ≤ F.eval (μ i) ^ 2 * |G.eval (μ i)| := by
  set w : ℝ := (derivative (nodal univ μ)).eval (μ i) * (nodal univ μ').eval (μ i) with hw
  have h_denominator : |G.eval (μ i)| ≤ |w| := by
    rw [hw, abs_mul]
    exact hG.trans (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_abs_derivative_nodal h.pairwise_left i))
  calc
    polyVec μ μ' (F * G) i ^ 2 = F.eval (μ i) ^ 2 * |G.eval (μ i)| * (|G.eval (μ i)| / |w|) := by
      rw [polyVec, ← hw, div_pow, Real.sq_sqrt (abs_nonneg w), eval_mul, mul_pow,
        ← sq_abs (G.eval _)]
      ring
    _ ≤ F.eval (μ i) ^ 2 * |G.eval (μ i)| :=
      mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h_denominator (abs_nonneg w))

/-- Let the roots `μ i` of `p = nodal univ μ` and `μ' j` of `q = nodal univ μ'` differ by at least
`1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`, and let `L = L' + 2 d + 1`. For
`a ≤ 2 d` the entry `(μ i) ^ a q (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of the vector
`polyVec μ μ' (X ^ a * q)` has modulus at most `D ^ a |q (μ i)| ^ (1 / 2) ≤ D ^ L`. -/
lemma abs_polyVec_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1) {a : ℕ}
    (ha : a ≤ 2 * d) (i : Fin L) :
    |polyVec μ μ' (X ^ a * nodal univ μ') i| ≤ D ^ L := by
  have hD : 0 ≤ D := zero_le_one.trans h.one_le
  refine abs_le_of_sq_le_sq ?_ (pow_nonneg hD L)
  calc
    polyVec μ μ' (X ^ a * nodal univ μ') i ^ 2
        ≤ (|μ i| ^ a) ^ 2 * |(nodal univ μ').eval (μ i)| := by
      rw [← abs_pow, sq_abs]
      simpa using h.polyVec_sq_le (F := X ^ a) le_rfl
    _ ≤ (D ^ a) ^ 2 * D ^ L' := by
      gcongr
      · exact h.abs_le i
      · exact abs_eval_nodal_le h.one_le (h.abs_sub_le i)
    _ ≤ (D ^ L) ^ 2 := by
      simpa [← pow_mul, ← pow_add] using pow_le_pow_right₀ h.one_le (by lia)

/-- Let the roots `μ i` of `p` and `μ' j` of `q` differ by at least `1`, with each `μ i` within
`D ≥ 1` of `0` and of the `μ' j`, and let `L = L' + 2 d + 1` and `q_j = q / (t - μ' j)`. The entry
`q_j (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` of the vector `polyVec` of `q_j`, multiplied by
`isometryScale μ μ' j = |p (μ' j) / q' (μ' j)| ^ (1 / 2)`, has modulus at most
`|p (μ' j) q_j (μ i)| ^ (1 / 2) ≤ D ^ L`. -/
lemma abs_isometryScale_mul_le (h : AreSeparatedNodes μ μ' D) (hL : L = L' + 2 * d + 1)
    (j : Fin L') (i : Fin L) :
    |isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i| ≤ D ^ L := by
  have hD : 0 ≤ D := zero_le_one.trans h.one_le
  have h_scale : isometryScale μ μ' j ^ 2 ≤ |(nodal univ μ).eval (μ' j)| := by
    rw [isometryScale, Real.sq_sqrt (abs_nonneg _), abs_div]
    exact div_le_self (abs_nonneg _) (one_le_abs_derivative_nodal h.pairwise_right j)
  have h_erase : |(nodal (univ.erase j) μ').eval (μ i)| ≤ |(nodal univ μ').eval (μ i)| := by
    rw [eval_nodal_eq_mul_erase j, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (h.one_le_abs_sub i j)
  have h_entry : polyVec μ μ' (nodal (univ.erase j) μ') i ^ 2 ≤
      |(nodal (univ.erase j) μ').eval (μ i)| := by
    simpa using h.polyVec_sq_le (F := 1) h_erase
  have h_left : |(nodal univ μ).eval (μ' j)| ≤ D ^ L :=
    abs_eval_nodal_le h.one_le fun k ↦ (abs_sub_comm (μ' j) (μ k)).trans_le (h.abs_sub_le k j)
  have h_right : |(nodal (univ.erase j) μ').eval (μ i)| ≤ D ^ L :=
    (abs_eval_nodal_le h.one_le (h.abs_sub_le i)).trans (pow_le_pow_right₀ h.one_le (by lia))
  refine abs_le_of_sq_le_sq ?_ (pow_nonneg hD L)
  calc
    (isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i) ^ 2
        ≤ |(nodal univ μ).eval (μ' j)| * |(nodal (univ.erase j) μ').eval (μ i)| := by
      rw [mul_pow]
      gcongr
    _ ≤ D ^ L * D ^ L := by gcongr
    _ = (D ^ L) ^ 2 := (sq _).symm

end AreSeparatedNodes

end Polynomials

section Matrices

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
  {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B D : ℝ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ}

/-- The matrix with the columns `v_{a + 1} = [t ^ a q]`, `a ≤ d`, where `q = nodal univ μ'` and
`[F] = polyVec μ μ' F`: through `e : X ⊕ Fin L ≃ n` the column has these coordinates on `Fin L` and
vanishes on `X`. -/
def positionVec (e : X ⊕ Fin L ≃ n) (μ : Fin L → ℝ) (μ' : Fin L' → ℝ) (d : ℕ) :
    Matrix n (Fin (d + 1)) ℂ :=
  (fromRows 0 (of fun (i : Fin L) (a : Fin (d + 1)) ↦
    (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ))).submatrix e.symm id

/-- The matrix `i₀` that, through `e` and `e'`, is `1` on `ℂ^X` and sends the `j`th of the other
basis vectors to the vector `[q_j]`, where `q_j = nodal (univ.erase j) μ'` and
`[F] = polyVec μ μ' F`, scaled by `isometryScale μ μ' j`. -/
def positionIsometry [DecidableEq X] (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (μ : Fin L → ℝ)
    (μ' : Fin L' → ℝ) : Matrix n m ℂ :=
  (fromBlocks 1 0 0 (of fun (i : Fin L) (j : Fin L') ↦
    (↑(isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i) : ℂ))).submatrix
    e.symm e'.symm

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- The columns of `positionVec e μ μ' d` vanish on the coordinates in `X`. -/
lemma positionVec_apply_inl (x : X) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inl x)) a = 0 := by simp [positionVec]

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- At the coordinate `e (Sum.inr i)`, the column of index `a` of `positionVec e μ μ' d` equals the
`i`th entry of the real vector `polyVec μ μ' (X ^ a * q)`, where `q = nodal univ μ'`. -/
lemma positionVec_apply_inr (i : Fin L) (a : Fin (d + 1)) :
    positionVec e μ μ' d (e (Sum.inr i)) a =
      (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ') i : ℂ) := by
  simp [positionVec]

omit [Fintype n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- The matrix `i₀ = positionIsometry e e' μ μ'` is the identity on `ℂ^X`: its column of index
`e' (Sum.inl x)` is the basis vector of index `e (Sum.inl x)`. -/
lemma positionIsometry_apply_inl [DecidableEq X] (i : n) (x : X) :
    positionIsometry e e' μ μ' i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0 := by
  obtain ⟨x' | i, rfl⟩ := e.surjective i <;> simp [positionIsometry, one_apply]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- For `j : Fin L'`, the column of index `e' (Sum.inr j)` of `positionIsometry e e' μ μ'` vanishes
on the coordinates `e (Sum.inl x)` with `x` in `X`. -/
lemma positionIsometry_apply_inl_inr [DecidableEq X] (x : X) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inl x)) (e' (Sum.inr j)) = 0 := by simp [positionIsometry]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- For `i : Fin L` and `j : Fin L'`, the entry of `positionIsometry e e' μ μ'` at
`(e (Sum.inr i), e' (Sum.inr j))` is `isometryScale μ μ' j` times the `i`th coordinate of
`polyVec μ μ' (nodal (univ.erase j) μ')`. -/
lemma positionIsometry_apply_inr_inr [DecidableEq X] (i : Fin L) (j : Fin L') :
    positionIsometry e e' μ μ' (e (Sum.inr i)) (e' (Sum.inr j)) =
      ((isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i : ℝ) : ℂ) := by
  simp [positionIsometry]

lemma alternatingSignForm_const_mul_left (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm (fun i : Fin L ↦ c * x i) y = c * alternatingSignForm x y := by
  simp [alternatingSignForm, mul_sum, mul_left_comm, mul_assoc]

lemma alternatingSignForm_const_mul_right (c : ℝ) (x y : Fin L → ℝ) :
    alternatingSignForm x (fun i : Fin L ↦ c * y i) = c * alternatingSignForm x y := by
  simp [alternatingSignForm, mul_sum, mul_left_comm]

omit [Fintype n] [DecidableEq n] [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
and let `L = L' + 2 d + 1`. The columns `[t ^ a q]`, `a ≤ d`, of `positionVec` have entries of norm
at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (a : Fin (d + 1)) : ‖positionVec e μ μ' d i a‖ ≤ D ^ L := by
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simpa [positionVec_apply_inl] using pow_nonneg (zero_le_one.trans h.one_le) L
  · simpa [positionVec_apply_inr] using h.abs_polyVec_le hL (a := a.val) (by lia) i

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
and let `L = L' + 2 d + 1`. The matrix `positionIsometry`, which is `1` on `ℂ^X` and has the scaled
vectors `[q_j]` as its other columns, has entries of norm at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_positionIsometry_le [DecidableEq X] (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (i : n) (j : m) : ‖positionIsometry e e' μ μ' i j‖ ≤ D ^ L := by
  have h_one_le : 1 ≤ D ^ L := one_le_pow₀ h.one_le
  have h_nonneg : 0 ≤ D ^ L := zero_le_one.trans h_one_le
  obtain ⟨x' | j, rfl⟩ := e'.surjective j
  · classical
    rw [positionIsometry_apply_inl]
    split_ifs <;> simpa
  · obtain ⟨x | i, rfl⟩ := e.surjective i
    · rwa [positionIsometry_apply_inl_inr, norm_zero]
    · simpa [positionIsometry_apply_inr_inr] using h.abs_isometryScale_mul_le hL j i

omit [Fintype n] [Fintype X] [DecidableEq n] in
/-- If the nodes are opposite and `d < L`, the columns of `positionVec e μ μ' d` are linearly
independent over `ℂ`. -/
lemma AreOppositeNodes.linearIndependent_positionVec (h : AreOppositeNodes μ μ') (hd : d < L) :
    LinearIndependent ℂ (positionVec e μ μ' d).col := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  suffices h_zero : c = 0 from congrFun h_zero
  let node (j : Fin (d + 1)) : Fin L := j.castLE hd
  have h_inj : Function.Injective fun j : Fin (d + 1) ↦ (μ (node j) : ℂ) :=
    Complex.ofReal_injective.comp (h.strictAnti.injective.comp (Fin.castLE_injective hd))
  refine eq_zero_of_forall_index_sum_mul_pow_eq_zero h_inj fun j ↦ ?_
  have h_entry : (∑ a : Fin (d + 1), c a * (μ (node j) : ℂ) ^ a.val) *
      polyVec μ μ' (nodal univ μ') (node j) = 0 := by
    simpa [positionVec_apply_inr, ← pow_mul_polyVec, sum_mul, mul_assoc] using
      congrFun hc (e (Sum.inr (node j)))
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (mod_cast h.polyVec_nodal_ne_zero _) h_entry

omit [Fintype X] in
/-- Let the nodes differ by at least `1`, with each `μ i` within `D ≥ 1` of `0` and of the `μ' j`,
let `L = L' + 2 d + 1`, and let the weight of the lowest `K`-type of `l`, acting as a diagonal
matrix, be `μ` on `Fin L`. The first column `v₁` of `positionVec` is `0` on `X` and has the entries
`q (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)` on `Fin L`. Then for `a ≤ 2 d` the entries of the `a`th
power of the diagonal matrix applied to `v₁`, which are those of `v₁` times `(μ i) ^ a`, have
modulus at most `D ^ L`. -/
lemma AreSeparatedNodes.norm_pow_mulVec_positionVec_le (h : AreSeparatedNodes μ μ' D)
    (hL : L = L' + 2 * d + 1) (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    {a : ℕ} (ha : a ≤ 2 * d) (i : n) :
    ‖(intDiagonal l.lowestKType ^ a *ᵥ (positionVec e μ μ' d).col 0) i‖ ≤ D ^ L := by
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simpa [diagonal_pow, mulVec_diagonal, positionVec_apply_inl] using
      pow_nonneg (zero_le_one.trans h.one_le) L
  · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
    have h_bound : |μ i ^ a * polyVec μ μ' (nodal univ μ') i| ≤ D ^ L := by
      simpa [pow_mul_polyVec] using h.abs_polyVec_le hL ha i
    simpa [diagonal_pow, mulVec_diagonal, positionVec_apply_inr, hi] using h_bound

variable [DecidableEq X]

omit [Fintype X] in
/-- Let `l` and `k` be Harish-Chandra parameters, each stored as twice its value, and let the
weights of their lowest `K`-types vanish on `X` and be `μ` and `μ'` on the other coordinates; the
weights act as diagonal matrices. The columns `v₁, …, v_{d + 1}` of `positionVec` are the vectors
`[t ^ a q]`, `a ≤ d`, extended by `0` on `X`, and `i₀ = positionIsometry e e' μ μ'` is `1` on `ℂ^X`
and has multiples of the vectors `[q_j]` as its other columns. Then `μ i₀ = i₀ μ'` modulo the span
of the `v_a`, as `μ [q_j] = μ' j [q_j] + v₁`. -/
lemma exists_intDiagonal_mul_positionIsometry
    (h_zero : ∀ x : X, l.lowestKType (e (Sum.inl x)) = 0)
    (h_zero' : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i)
    (hμ' : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) = μ' j) :
    ∃ C : Matrix (Fin (d + 1)) m ℂ, intDiagonal l.lowestKType * positionIsometry e e' μ μ' =
      positionIsometry e e' μ μ' * intDiagonal k.lowestKType +
        positionVec e μ μ' d * C := by
  -- Only `v₁` is needed: its coefficient in the column of index `e' (Sum.inr j)` is the scale.
  let coeff (j : m) : ℂ :=
    Sum.elim 0 (fun j : Fin L' ↦ (isometryScale μ μ' j : ℂ)) (e'.symm j)
  let C : Matrix (Fin (d + 1)) m ℂ := of fun a j ↦ if a = 0 then coeff j else 0
  refine ⟨C, ?_⟩
  ext i j
  have h_mul : (positionVec e μ μ' d * C) i j = positionVec e μ μ' d i 0 * coeff j := by
    simp [C, mul_apply]
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, h_mul]
  obtain ⟨x' | j, rfl⟩ := e'.surjective j
  · obtain ⟨x | i, rfl⟩ := e.surjective i <;>
      simp [coeff, positionIsometry_apply_inl, h_zero, h_zero']
  · obtain ⟨x | i, rfl⟩ := e.surjective i
    · simp [positionIsometry_apply_inl_inr, positionVec_apply_inl]
    · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
      have hj : (k.lowestKType (e' (Sum.inr j)) : ℂ) = μ' j := mod_cast hμ' j
      let w : ℝ := polyVec μ μ' (nodal (univ.erase j) μ') i
      let s : ℝ := isometryScale μ μ' j
      have h_shift : μ i * (s * w) = s * w * μ' j + polyVec μ μ' (nodal univ μ') i * s := by
        linear_combination s * mul_polyVec_erase (μ := μ) (μ' := μ') j i
      simpa [coeff, positionIsometry_apply_inr_inr, positionVec_apply_inr, hi, hj]
        using congrArg Complex.ofReal h_shift

end Matrices

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems at a real place: length and norm bounds, lattice basis, discriminant

The file sets up the objects that connect the analysis at one real place with the filling argument.
`New.Shape.G₁` is the unitary group of a hermitian form made of ϱ hyperbolic planes, a positive
space X₀ with basis κ and a vector z with h(z, z) = −1. The frame is (e₁, …, e_ϱ, z). The Bessel
subgroup `New.Shape.Form.besselS` is generated by the unipotent group 𝖴 = `New.Shape.Form.besselU`
and by `New.Shape.Form.besselH` = U(X₀). `New.frameVector y a` is the image under `y⁻¹` of the
`a`-th frame vector. The file first proves elementary bounds on the length `New.besselLength y`, the
infimum of `‖s * y‖ + 1` over `s` in `besselS`. It then defines the lattice basis, the discriminant
𝗀 and the link, and the structure `New.BesselSystem` listing what is used of a Bessel function W and
its cut W♭. Norms on G₁ are those of the Euclidean norm for which the basis e_a, x_i, z, e*_a is
orthonormal. The frame has n = ϱ + 1 vectors.

## Main definitions and results

* `New.norm_add_one_le_of_mem_frameBox`: `‖y‖` is bounded by the lengths of `y⁻¹ e_a`, `y⁻¹ z` and
  `y⁻¹ e*_a`.
* `New.orthoFrame`, `New.gramSchmidtMatrix`: Gram–Schmidt for the frame. The orthogonal vectors are
  left invariant under `besselS` (`New.orthoFrame_besselS_mul`), and the Bessel length bounds their
  lengths on both sides (`New.norm_orthoFrame_mem_Icc`). The triangular matrix depends continuously
  on the point (`New.continuous_gramSchmidtMatrix`).
* `New.besselLength_le_of_norm_orthoFrame`: conversely, these lengths bound `besselLength y`; the
  proof corrects `y` on the left until the first bound applies. `New.besselLength_le_of_dual` is the
  case of a frame with a bounded triangular dual system.
* `New.besselLatticeBasis`: the basis of the lattice, in which `x_{k₀}` is replaced by
  `v = x_{k₀} / p̄ + z / N`. `New.gram_besselLatticeBasis` gives its Gram matrix, with middle block
  `New.latticeMiddleGram`.
* `New.frameDisc`: the quantity `|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `New.leadingMinor`,
  written `𝗀`. Up to sign it is the Gram determinant of the frame and its image under an isometry
  (`New.det_gram_framePair`).
* `New.IsCutPair`: the L² bounds of W and W♭, the support of W♭, and decay below a common integrable
  majorant (`New.IsDecayMajorant`).

Notions from other files:
* `New.Shape.besselFrame`: The indices of the frame (e₁, …, e_ϱ, z) among the basis indices.
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.

## Relation to the literature

References on Bessel functions and kernels are in `New.Spanning.Bessel.FillingData`; references on
the decay of discrete series coefficients are in `New.Spanning.Bessel.CutTailBound`.
-/

noncomputable section

/-!
## Frame vectors and the Bessel length

Norms of matrices are `L²` operator norms.
-/

section SizeFunction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Matrix.Norms.L2Operator

namespace New

variable {𝔰 : Shape} {y s : 𝔰.G₁} (a : Fin (𝔰.ϱ + 1))

lemma besselLength_besselS_mul (hs : s ∈ besselS) : besselLength (s * y) = besselLength y :=
  (Equiv.mulRight ⟨s, hs⟩).iInf_congr (by simp [mul_assoc])

end New

end SizeFunction

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

variable (𝔰 : Shape)

/-! ### Constants -/

lemma Shape.openCellConst_pos (𝔰 : Shape) : 0 < 𝔰.openCellConst := by
  refine mul_pos (div_pos (volU_pos _) (volU_pos _)) ?_
  rw [sphereDensity]
  positivity

variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] [DecidableEq I] (W : 𝔰.G₁ → EuclideanSpace ℂ I)

/-! ### The scaled length and the bounds at a real place -/

lemma one_le_scaledBesselLength (y : 𝔰.G₁) (b : ℝ) : 1 ≤ scaledBesselLength y b := le_max_left _ _

/-- If `2 ≤ b` and the length `besselLength y` exceeds half of `b ^ (6 n + 2)`, with n = ϱ + 1, then
the scaled length `max 1 (besselLength y / b ^ (6 n))` is at least `b`. -/
lemma le_scaledBesselLength {y : 𝔰.G₁} {b : ℝ} (hb : 2 ≤ b)
    (h_large : b ^ (6 * 𝔰.n + 2) / 2 < besselLength y) : b ≤ scaledBesselLength y b := by
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).2 (le_trans ?_ h_large.le))
  calc b * b ^ (6 * 𝔰.n) = b * b ^ (6 * 𝔰.n) * 2 / 2 := by ring
    _ ≤ b * b ^ (6 * 𝔰.n) * b / 2 := by gcongr
    _ = b ^ (6 * 𝔰.n + 2) / 2 := by ring

/-- The family that is `W` on the full side and `W'` on the cut side. -/
abbrev FullOrCut.select {α : Type*} (W W' : α) : FullOrCut → α
  | .full => W
  | .cut => W'

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Lengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {T} {i j : ℕ}
  {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a : Fin 𝔰.ϱ} {p q : ℕ → Aˣ} {r : Aˣ} {S : Size T}
  {X Z : Matrix l 𝔰.BesselIndex A}

/-! ### Quotients along the frame

For `l ≤ ϱ` the space Y^(l) is the quotient of the vectors orthogonal to e_0, …, e_(l-1) by the span
of these vectors, so e_a lies in Y^(a). Its elements are handled through their lifts. -/

section Lifts

variable {l : ℕ} {ω ω' o : 𝔰.BesselIndex → A}

/-- Congruence modulo the e_b, b < l, is symmetric. -/
lemma CongrBelow.symm {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') : CongrBelow l ω' ω :=
  fun k hk ↦ (h k hk).symm

/-- Congruence modulo the e_b, b < l, is transitive. -/
lemma CongrBelow.trans {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' ω'' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (h' : CongrBelow l ω' ω'') : CongrBelow l ω ω'' :=
  fun k hk ↦ (h' k hk).trans (h k hk)

/-- For l ≤ ϱ, a vector congruent modulo the e_b, b < l, to a vector orthogonal to these e_b is
orthogonal to them as well. -/
lemma IsOrthogonalBelow.of_congrBelow {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ}
    {ω ω' : 𝔰.BesselIndex → A} (hω : IsOrthogonalBelow l ω) (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    IsOrthogonalBelow l ω' :=
  fun b hb ↦ (h.apply_eStar hl b).trans (hω b hb)

/-- A multiple of a vector orthogonal to the e_b, b < l, is orthogonal to them. -/
lemma IsOrthogonalBelow.smul {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ} {ω : 𝔰.BesselIndex → A}
    (hω : IsOrthogonalBelow l ω) (c : A) : IsOrthogonalBelow l (c • ω) :=
  fun b hb ↦ by simp [hω b hb]

/-- Congruence modulo the e_b, b < l, is kept under multiplication by a scalar. -/
lemma CongrBelow.smul {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (c : A) : CongrBelow l (c • ω) (c • ω') :=
  fun k hk ↦ by simp [h k hk]

/-- The unipotent group U_(<l) = `unipotentBelow l` keeps the coordinates of level at least l of a
vector orthogonal to the e_b, b < l. For l ≤ ϱ this says that it acts as 1 on Y^(l). -/
lemma IsOrthogonalBelow.congrBelow_mulVec (hω : IsOrthogonalBelow l ω) (hu : u ∈ unipotentBelow l) :
    CongrBelow l ω ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω) := by
  intro k hk
  -- An index of level at least l is some e*_b, or its floor is at least its level.
  have hk_kept : l ≤ floorOf k ∨ 𝔰.ϱ < level k := by grind [floorOf_level_cases k]
  exact unipotentBelow_mulVec_apply hu hω k hk_kept

/-- Let l ≤ ϱ, and let o be orthogonal to the e_b, b < l. The product ⟨ω, o⟩ for the Gram matrix
`T.splitGram` depends only on the class of its left argument ω modulo these e_b. -/
lemma CongrBelow.form_eq_left (h : CongrBelow l ω ω') (ho : IsOrthogonalBelow l o) (hl : l ≤ 𝔰.ϱ) :
    star ω' ⬝ᵥ T.splitGram *ᵥ o = star ω ⬝ᵥ T.splitGram *ᵥ o := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain hk | hk := le_or_gt l (level k)
  · simp [h k hk]
  · obtain ⟨b, hb, rfl⟩ : ∃ b : Fin 𝔰.ϱ, b.val < l ∧ k = inl b := exists_eq_inl_of_level_lt hk hl
    have h_zero : (T.splitGram *ᵥ o) (inl b) = 0 := by simp [ho b hb]
    rw [h_zero, mul_zero, mul_zero]

/-- Let l ≤ ϱ = `𝔰.ϱ`, the number of hyperbolic planes, and let o be orthogonal to the e_b, b < l.
The product ⟨o, ω⟩ for the Gram matrix `T.splitGram` depends only on the class of its right argument
ω modulo these e_b. So it is unchanged when ω is replaced by a vector ω' congruent to it. -/
lemma CongrBelow.form_eq_right (h : CongrBelow l ω ω') (ho : IsOrthogonalBelow l o) (hl : l ≤ 𝔰.ϱ) :
    star o ⬝ᵥ T.splitGram *ᵥ ω' = star o ⬝ᵥ T.splitGram *ᵥ ω := by
  rw [dotProduct_mulVec, dotProduct_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain hk | hk := le_or_gt l (level k)
  · rw [h k hk]
  · obtain ⟨b, hb, rfl⟩ : ∃ b : Fin 𝔰.ϱ, b.val < l ∧ k = inl b := exists_eq_inl_of_level_lt hk hl
    have h_zero : (star o ᵥ* T.splitGram) (inl b) = 0 := by simp [ho b hb]
    rw [h_zero, zero_mul, zero_mul]

omit [StarRing A] in
/-- From congruence modulo e_0, …, e_a to congruence modulo e_0, …, e_(a-1), where `inl b` is the
index of e_b. Let ω' be congruent to ω modulo the e_b, b ≤ a, and let f be congruent to e_a modulo
the e_b, b < a. Then ω' - c f is congruent to ω modulo the e_b, b < a, where c is the coordinate of
ω' - ω at e_a. -/
lemma CongrBelow.sub_smul {f : 𝔰.BesselIndex → A} (h : CongrBelow (a + 1) ω ω')
    (hf : CongrBelow a (Pi.single (inl a) 1) f) :
    CongrBelow a ω (ω' - (ω' (inl a) - ω (inl a)) • f) := by
  intro k hk
  obtain rfl | h_ne := eq_or_ne k (inl a)
  · have hf_one : f (inl a) = 1 := by simp [hf (inl a) hk]
    simp [hf_one]
  · have h_level : a + 1 ≤ level k := by
      by_contra! h_lt
      obtain ⟨b, hb, rfl⟩ : ∃ b : Fin 𝔰.ϱ, b.val < a + 1 ∧ k = inl b :=
        exists_eq_inl_of_level_lt h_lt a.is_lt
      have h_le : a.val ≤ b.val := by simpa [level] using hk
      have h_eq : b = a := Fin.ext (by lia)
      exact h_ne (congrArg inl h_eq)
    have hf_zero : f k = 0 := by simp [hf k hk, h_ne]
    simp [hf_zero, h k h_level]

/-- Write ⟨v, w⟩ for the form with Gram matrix `T.splitGram`, so that ⟨e_a, ζ⟩ is the coordinate of
ζ at e*_a (index `eStar a`). Let ζ be a dual of e_a, that is, orthogonal to the e_b, b < a, with
⟨e_a, ζ⟩ = 1, and let ζ' be congruent to ζ modulo these e_b. Let ω be orthogonal to the e_b, b ≤ a,
and let ω' be congruent to ω modulo these vectors. Then ⟨ζ', ω'⟩ - ⟨ζ, ω⟩ is the coordinate of ω' -
ω at e_a. -/
lemma CongrBelow.form_sub_form {ζ ζ' : 𝔰.BesselIndex → A} (h : CongrBelow (a + 1) ω ω')
    (hω : IsOrthogonalBelow (a + 1) ω) (hζ : IsOrthogonalBelow a ζ) (hζ_one : ζ (eStar a) = 1)
    (hζ' : CongrBelow a ζ ζ') :
    star ζ' ⬝ᵥ T.splitGram *ᵥ ω' - star ζ ⬝ᵥ T.splitGram *ᵥ ω = ω' (inl a) - ω (inl a) := by
  -- The vector ω' - c e_a is congruent to ω modulo the e_b, b < a, and ⟨ζ', e_a⟩ = 1.
  set c : A := ω' (inl a) - ω (inl a)
  have ha : a.val ≤ 𝔰.ϱ := a.is_lt.le
  have h_congr : CongrBelow a ω (ω' - c • Pi.single (inl a) 1) := h.sub_smul (.refl a _)
  have hω_orth : IsOrthogonalBelow a ω := fun b hb ↦ hω b (hb.trans a.val.lt_succ_self)
  have h_one : star ζ' ⬝ᵥ T.splitGram *ᵥ Pi.single (inl a) 1 = 1 := by
    rw [dotProduct_mulVec]
    simp [hζ'.apply_eStar ha, hζ_one]
  have h_lift : star ζ' ⬝ᵥ T.splitGram *ᵥ ω' - c = star ζ ⬝ᵥ T.splitGram *ᵥ ω :=
    calc star ζ' ⬝ᵥ T.splitGram *ᵥ ω' - c
      _ = star ζ' ⬝ᵥ T.splitGram *ᵥ (ω' - c • Pi.single (inl a) 1) := by
        rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, h_one, smul_eq_mul, mul_one]
      _ = star ζ' ⬝ᵥ T.splitGram *ᵥ ω := h_congr.form_eq_right (hζ.of_congrBelow hζ' ha) ha
      _ = star ζ ⬝ᵥ T.splitGram *ᵥ ω := hζ'.form_eq_left hω_orth ha
  rw [← h_lift, sub_sub_cancel]

end Lifts

namespace Size

/-- The vector y has length at most L^i at the point g: the vector g⁻¹ y has size i. Here and below
L is the scale of the sizes `S`. -/
def LengthLeAt (g : T.G) (i : ℕ) (y : 𝔰.BesselIndex → A) : Prop :=
  g⁻¹.val.val *ᵥ y ∈ S.vecsOfSize i

/-- Some vector congruent to y modulo the e_b, b < l, has length at most L^i at g. For l ≤ ϱ and y
orthogonal to these e_b, this bounds the induced length of the class of y in Y^(l). -/
def InducedLengthLe (g : T.G) (l i : ℕ) (y : 𝔰.BesselIndex → A) : Prop :=
  ∃ y' : 𝔰.BesselIndex → A, CongrBelow l y y' ∧ S.LengthLeAt g i y'

/-- The vector e_a is balanced in Y^(a) at g, with bound L^i: its class has induced length at most
L^i, and it has a dual of length at most L^i, a vector ζ orthogonal to the e_b, b < a, with
⟨e_a, ζ⟩ = 1. The short dual stands for a lower bound on the length at a real place and for
primitivity at the finite places. -/
structure IsBalanced (g : T.G) (a : Fin 𝔰.ϱ) (i : ℕ) : Prop where
  /-- The class of e_a in Y^(a) has induced length at most L^i. -/
  inducedLengthLe : S.InducedLengthLe g a i (Pi.single (inl a) 1)
  /-- Some ζ orthogonal to the e_b, b < a, with ⟨e_a, ζ⟩ = 1 has length at most L^i. -/
  exists_dual : ∃ ζ : 𝔰.BesselIndex → A, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i
    ζ

/-- The vector ω read at g agrees modulo r with a vector ω' read at g', where ω' is congruent to ω
modulo the e_b, b < l: the vector (g⁻¹ ω - g'⁻¹ ω') / r has size i. -/
def AgreesModulo (r : Aˣ) (g g' : T.G) (l i : ℕ) (ω : 𝔰.BesselIndex → A) : Prop :=
  ∃ ω' : 𝔰.BesselIndex → A, CongrBelow l ω ω' ∧
    r⁻¹.val • (g⁻¹.val.val *ᵥ ω - g'⁻¹.val.val *ᵥ ω') ∈ S.vecsOfSize i

/-- The lengths at g and g' on Y^(l) differ by at most L^t, modulo r: a vector orthogonal to the
e_b, b < l, of length at most L^i at g agrees modulo r, up to size i + t, with a lift of its class
read at g'. For r = 1 the class then has length at most L^(i+t+1) at g'. The comparison goes from g
to g' only, and for general r it asks for a congruence, not only for a bound on lengths. -/
def GaugesDifferLe (r : Aˣ) (g g' : T.G) (l t : ℕ) : Prop :=
  ∀ (i : ℕ) (ω : 𝔰.BesselIndex → A),
    IsOrthogonalBelow l ω → S.LengthLeAt g i ω → S.AgreesModulo r g g' l (i + t) ω

/-- The vector e_a has a short dual ζ for the points g and g': ζ is orthogonal to the e_b, b < a,
⟨e_a, ζ⟩ = 1, the length of ζ at g is at most L^i, and ζ read at g agrees modulo r, up to size i,
with a lift of its class in Y^(a) read at g'. -/
def HasShortDual (r : Aˣ) (g g' : T.G) (a : Fin 𝔰.ϱ) (i : ℕ) : Prop :=
  ∃ ζ : 𝔰.BesselIndex → A,
    IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i ζ ∧ S.AgreesModulo r g g' a i ζ

/-- If the head `p` of length `j` is adapted to the sizes `S` (the inverses of the products p₀ ⋯
p_(l-1), l ≤ j, have size 1), so is the head `star p` of its conjugates. -/
lemma IsHead.star_head (hp : S.IsHead j p) : S.IsHead j (star p) := by
  simpa [IsHead, ← star_prod, neg_mem_iff_and_star_mem_iff] using hp

/-- The negative of a number of size i has size i. -/
lemma neg_mem_ofSize (h : α ∈ S.ofSize i) : -α ∈ S.ofSize i :=
  S.neg_mem_iff_and_star_mem_iff.left.mpr h

/-- The conjugate of a number of size i has size i. -/
lemma star_mem_ofSize (h : α ∈ S.ofSize i) : star α ∈ S.ofSize i :=
  S.neg_mem_iff_and_star_mem_iff.right.mpr h

/-- A sign does not change the size. -/
lemma neg_one_pow_mul_mem_ofSize (h : α ∈ S.ofSize i) (k : ℕ) : (-1) ^ k * α ∈ S.ofSize i := by
  obtain h_pow | h_pow := neg_one_pow_eq_or A k
  · rwa [h_pow, one_mul]
  · rw [h_pow, neg_one_mul]
    exact neg_mem_ofSize h

/-- A sum of at most ϱ + 1 terms of size i has size i + 1. -/
lemma sum_fin_mem_ofSize {f : Fin j → A} (hj : j ≤ 𝔰.ϱ + 1) (hf : ∀ a : Fin j, f a ∈ S.ofSize i) :
    ∑ a : Fin j, f a ∈ S.ofSize (i + 1) := by
  -- the rank `𝔰.r` is the number of basis indices
  have h_card : Fintype.card (Fin j) ≤ 𝔰.r + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    lia
  exact S.sum_mem_ofSize h_card hf

/-- The difference of two numbers of size i has size i + 1. -/
lemma sub_mem_ofSize (hα : α ∈ S.ofSize i) (hβ : β ∈ S.ofSize i) : α - β ∈ S.ofSize (i + 1) := by
  have h_terms : ∀ a : Fin 2, ![α, -β] a ∈ S.ofSize i := by simp [hα, neg_mem_ofSize hβ]
  simpa [sub_eq_add_neg] using S.sum_mem_ofSize (by simp +arith) h_terms

/-- The identity matrix has every size. -/
lemma HasMatrixSize.one : S.HasMatrixSize i (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  simp [HasMatrixSize, Matrix.one_apply, ite_mem, zero_one_mem_ofSize]

/-- The difference of two matrices of size i has size i + 1. -/
lemma HasMatrixSize.sub (hX : S.HasMatrixSize i X) (hZ : S.HasMatrixSize i Z) :
    S.HasMatrixSize (i + 1) (X - Z) :=
  fun a b ↦ sub_mem_ofSize (hX a b) (hZ a b)

/-- The Gram matrix `T.splitGram` has size 1. -/
lemma hasMatrixSize_splitGram : S.HasMatrixSize 1 T.splitGram := S.splitGram_and_inv_mem.left

/-- If v has size j and the entries of w on the support of v have size i, then the dot product of
w and v has size i + j + 1. -/
lemma dotProduct_mem_ofSize (hw : ∀ a : 𝔰.BesselIndex, v a ≠ 0 → w a ∈ S.ofSize i)
    (hv : v ∈ S.vecsOfSize j) :
    w ⬝ᵥ v ∈ S.ofSize (i + j + 1) := by
  have h_term (a : 𝔰.BesselIndex) : w a * v a ∈ S.ofSize (i + j) := by
    by_cases ha : v a = 0
    · simp [ha, zero_one_mem_ofSize]
    · exact S.mul_mem_ofSize (hw a ha) (hv a)
  exact S.sum_mem_ofSize (by simp) h_term

/-- A matrix of size i maps vectors of size j to vectors of size i + j + 1. -/
lemma HasMatrixSize.mulVec (hX : S.HasMatrixSize i X) (hv : v ∈ S.vecsOfSize j) :
    X *ᵥ v ∈ S.vecsOfSize (i + j + 1) :=
  fun a ↦ dotProduct_mem_ofSize (fun n _ ↦ hX a n) hv

/-- The product of matrices of sizes i and j has size i + j + 1. -/
lemma HasMatrixSize.mul {Y : Matrix 𝔰.BesselIndex n A} (hX : S.HasMatrixSize i X)
    (hY : S.HasMatrixSize j Y) : S.HasMatrixSize (i + j + 1) (X * Y) :=
  fun a b ↦ by
    rw [mul_apply']
    exact dotProduct_mem_ofSize (fun m _ ↦ hX a m) fun m ↦ hY m b

/-- A vector of size i has every larger size. -/
lemma mem_vecsOfSize_mono {v : n → A} (h : v ∈ S.vecsOfSize i) (hij : i ≤ j := by lia) :
    v ∈ S.vecsOfSize j :=
  fun a ↦ mem_ofSize_mono (h a) hij

/-- A number of size i times a vector of size j is a vector of size i + j. -/
lemma smul_mem_vecsOfSize {v : n → A} (hα : α ∈ S.ofSize i) (hv : v ∈ S.vecsOfSize j) :
    α • v ∈ S.vecsOfSize (i + j) :=
  fun a ↦ S.mul_mem_ofSize hα (hv a)

/-- The difference of two vectors of size i has size i + 1. -/
lemma sub_mem_vecsOfSize {v w : n → A} (hv : v ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize i) :
    v - w ∈ S.vecsOfSize (i + 1) :=
  fun a ↦ sub_mem_ofSize (hv a) (hw a)

/-- The basis vectors have every size. -/
lemma single_mem_vecsOfSize (k : 𝔰.BesselIndex) :
    (Pi.single k 1 : 𝔰.BesselIndex → A) ∈ S.vecsOfSize i := by
  intro a
  simp [Pi.single_apply, ite_mem, zero_one_mem_ofSize]

/-- At the point 1, having length at most L^i means having size i. -/
lemma lengthLeAt_one_iff : S.LengthLeAt 1 i v ↔ v ∈ S.vecsOfSize i := by simp [LengthLeAt]

/-- The vector g v has length at most L^i at g if and only if v has size i. -/
lemma lengthLeAt_mulVec_iff : S.LengthLeAt g i (g.val.val *ᵥ v) ↔ v ∈ S.vecsOfSize i := by
  simp [LengthLeAt]

/-- If v has size i and w has size j, then the product ⟨v, w⟩ for the form `T.splitGram` has size
i + j + 3. -/
lemma form_mem_ofSize (hv : v ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize j) :
    star v ⬝ᵥ T.splitGram *ᵥ w ∈ S.ofSize (i + j + 3) := by
  have h_gram : T.splitGram *ᵥ w ∈ S.vecsOfSize (1 + j + 1) := hasMatrixSize_splitGram.mulVec hw
  exact mem_ofSize_mono (dotProduct_mem_ofSize (fun a _ ↦ star_mem_ofSize (hv a)) h_gram)

/-- The form respects closeness modulo r. Write ⟨v, w⟩ for the form with Gram matrix `T.splitGram`.
Let r be a self-adjoint unit of size 1. If v and (v - v') / r have size i, and w and (w - w') / r
have size j, then (⟨v', w'⟩ - ⟨v, w⟩) / r has size i + j + 6. -/
lemma form_sub_form_mem_ofSize {v' w' : 𝔰.BesselIndex → A} (hr_star : star r.val = r)
    (hr_size : r.val ∈ S.ofSize 1) (hv : v ∈ S.vecsOfSize i)
    (hv' : r⁻¹.val • (v - v') ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize j)
    (hw' : r⁻¹.val • (w - w') ∈ S.vecsOfSize j) :
    r⁻¹.val * (star v' ⬝ᵥ T.splitGram *ᵥ w' - star v ⬝ᵥ T.splitGram *ᵥ w) ∈
      S.ofSize (i + j + 6) := by
  have hv'_eq : v' = v - r.val • r⁻¹.val • (v - v') := by simp [smul_smul]
  have hv'_size : v' ∈ S.vecsOfSize (1 + i + 1) := by
    rw [hv'_eq]
    exact sub_mem_vecsOfSize (mem_vecsOfSize_mono hv) (smul_mem_vecsOfSize hr_size hv')
  have hr_inv : star r⁻¹.val = r⁻¹.val := by simp [← inverse_star_unit, hr_star]
  have h_terms : r⁻¹.val * (star v' ⬝ᵥ T.splitGram *ᵥ w' - star v ⬝ᵥ T.splitGram *ᵥ w) =
      -(star v' ⬝ᵥ T.splitGram *ᵥ (r⁻¹.val • (w - w'))) -
        star (r⁻¹.val • (v - v')) ⬝ᵥ T.splitGram *ᵥ w := by
    simp only [star_smul, hr_inv, star_sub, mulVec_smul, mulVec_sub, dotProduct_smul,
      smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul]
    ring
  have h_left : star v' ⬝ᵥ T.splitGram *ᵥ (r⁻¹.val • (w - w')) ∈ S.ofSize (i + j + 5) :=
    mem_ofSize_mono (form_mem_ofSize hv'_size hw')
  have h_right : star (r⁻¹.val • (v - v')) ⬝ᵥ T.splitGram *ᵥ w ∈ S.ofSize (i + j + 5) :=
    mem_ofSize_mono (form_mem_ofSize hv' hw)
  rw [h_terms]
  exact sub_mem_ofSize (neg_mem_ofSize h_left) h_right

/-- For the sizes `S` (a matrix has size i if all its entries do): if `Z` is a square matrix of
order `j ≤ 𝔰.ϱ`, with ϱ the number of hyperbolic planes, and `Z` has size 7, then `Z.det` has size
`8 * j`. -/
lemma det_mem_ofSize (Z : Matrix (Fin j) (Fin j) A) (hj : j ≤ 𝔰.ϱ) (hZ : S.HasMatrixSize 7 Z) :
    Z.det ∈ S.ofSize (8 * j) := by
  induction j with
  | zero => simp [zero_one_mem_ofSize]
  | succ j ih =>
    -- Expand along the first row: each term has size 7 + 8 j, and the sum costs one more.
    have h_minor (b : Fin (j + 1)) : S.HasMatrixSize 7 (Z.submatrix Fin.succ b.succAbove) :=
      fun a c ↦ hZ a.succ (b.succAbove c)
    have h_term (b : Fin (j + 1)) :
        (-1) ^ (b : ℕ) * Z 0 b * (Z.submatrix Fin.succ b.succAbove).det ∈ S.ofSize (7 + 8 * j) :=
      S.mul_mem_ofSize (neg_one_pow_mul_mem_ofSize (hZ 0 b) b)
        (ih _ (Nat.le_of_succ_le hj) (h_minor b))
    rw [det_succ_row_zero]
    exact mem_ofSize_mono (sum_fin_mem_ofSize (Nat.le_succ_of_le hj) h_term)

/-- For the sizes `S`: let `Z` be a square matrix of order `j + 1`, where `j ≤ 𝔰.ϱ` and ϱ is the
number of hyperbolic planes. If the last row `Z (last j)` has size 9 and the other rows have size 7,
then `Z.det` has size `9 * (j + 1)`. -/
lemma det_mem_ofSize_of_last_row {j : ℕ} (Z : Matrix (Fin (j + 1)) (Fin (j + 1)) A) (hj : j ≤ 𝔰.ϱ)
    (h_rows : S.HasMatrixSize 7 (Z.submatrix castSucc id)) (h_last : Z (last j) ∈ S.vecsOfSize 9) :
    Z.det ∈ S.ofSize (9 * (j + 1)) := by
  -- Expand along the last row: each term has size 9 + 8 j, and the sum costs one more.
  have h_minor (b : Fin (j + 1)) : S.HasMatrixSize 7 (Z.submatrix castSucc b.succAbove) :=
    fun a c ↦ h_rows a (b.succAbove c)
  have h_term (b : Fin (j + 1)) : (-1) ^ ((last j).val + b.val) * Z (last j) b *
      (Z.submatrix (last j).succAbove b.succAbove).det ∈ S.ofSize (9 + 8 * j) := by
    rw [succAbove_last]
    exact S.mul_mem_ofSize (neg_one_pow_mul_mem_ofSize (h_last b) _)
      (det_mem_ofSize _ hj (h_minor b))
  -- For j = 0 there is one term and the bound has no room for a sum.
  obtain _ | j := j
  · rw [det_eq_elem_of_card_eq_one (Fintype.card_fin _) (last 0)]
    exact h_last (last 0)
  · rw [det_succ_row Z (last (j + 1))]
    exact mem_ofSize_mono (sum_fin_mem_ofSize (Nat.succ_le_succ hj) h_term)

/-- Let the Gram matrix J = `T.splitGram` be hermitian and invertible (`IsHermitianUnit`), and let X
be the adjoint of Y for J, that is, J X = Yᴴ J. Sizes are those of `S`, and a vector has size i if
all its entries do. If the rows n of Y with J n b ≠ 0 have size i, then the entries of the column b
of X have size i + 4. -/
lemma adjoint_apply_mem_ofSize {T : 𝔰.Form A} {i : ℕ} [IsHermitianUnit T.splitGram] {S : Size T}
    {X Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A}
    (hXY : T.splitGram * X = Yᴴ * T.splitGram) (a b : 𝔰.BesselIndex)
    (hY : ∀ n : 𝔰.BesselIndex, T.splitGram n b ≠ 0 → Y n ∈ S.vecsOfSize i) :
    X a b ∈ S.ofSize (i + 4) := by
  -- X = J⁻¹ (Yᴴ J), where J and J⁻¹ have size 1 and each product costs one more.
  have h_det : IsUnit T.splitGram.det := IsHermitianUnit.isUnit.map detMonoidHom
  have hX : X = T.splitGram⁻¹ * (Yᴴ * T.splitGram) := by
    rw [← hXY, nonsing_inv_mul_cancel_left _ X h_det]
  have h_col (m : 𝔰.BesselIndex) : (Yᴴ * T.splitGram) m b ∈ S.ofSize (i + 1 + 1) := by
    rw [mul_apply']
    exact dotProduct_mem_ofSize (fun n hn ↦ star_mem_ofSize (hY n hn m))
      fun n ↦ hasMatrixSize_splitGram n b
  have h_gram_inv : S.HasMatrixSize 1 T.splitGram⁻¹ := S.splitGram_and_inv_mem.right
  rw [hX, mul_apply']
  exact mem_ofSize_mono (dotProduct_mem_ofSize (fun n _ ↦ h_gram_inv a n) h_col)

/-- If the matrix of x, an element of the unitary group of J = `T.splitGram`, has size i, then the
matrix of x⁻¹ has size i + 4, since J x⁻¹ = xᴴ J. -/
lemma HasMatrixSize.inv [IsHermitianUnit T.splitGram]
    {x : T.G} {S : Size T} (h : S.HasMatrixSize i x.val.val) :
    S.HasMatrixSize (i + 4) x⁻¹.val.val :=
  fun a b ↦ adjoint_apply_mem_ofSize (U.form_mul_inv_eq x) a b fun n _ ↦ h n

end Size

end Size

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TwoGauges
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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
# Comparing the lengths at two points; minors and heads

Each isometry g of the form `T.splitGram` gives a gauge, the size of g⁻¹ y, on vectors y. The
gauges at two points differ little on Y^(l-1) if they differ little on Y^(l), the frame vector
e_(l-1) has short lifts at both points, and it has a short dual that looks nearly the same from both
points. Over a head, such duals come from determinants of blocks of the isometries (Cramer's rule).

Notions from other files:
* `S.ofSize i`, `S.vecsOfSize i`, `S.HasMatrixSize i`: the numbers x of size i (|x| ≤ L^i at a real
  place, L^i x integral at the finite places, for a fixed scale L), and the vectors and matrices all
  of whose entries have size i.
* Y^(l): the vectors orthogonal to e_0, …, e_(l-1) (`IsOrthogonalBelow l`) modulo the span of these
  (`CongrBelow l`). The basis vectors e_a and e*_a have the indices `inl a` and `eStar a`.
* `S.GaugesDifferLe r g g' l t`: for each ω orthogonal to e_0, …, e_(l-1) with g⁻¹ ω of size i, the
  class of ω in Y^(l) has a lift ω' such that (g⁻¹ ω - g'⁻¹ ω') / r has size i + t.
* R^(l) = `partialUnitriangularGroup l`: the isometries that change each frame vector of index below
  l by a combination of the earlier ones. U_(<l) = `unipotentBelow l`: the isometries that are
  unitriangular when all basis vectors other than e_a, e*_a (a < l) are put on one middle level.
* `S.IsHead j p`: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. The Weyl element
  w_p = `weylElem j p` sends e_a to p_a e*_a for a < j.

## Main definitions and results

* `New.Floors.Size.GaugesDifferLe.of_succ`,
  `New.Floors.Size.GaugesDifferLe.on_whole_space_of_hasShortDual`: the recursion down the quotients.
* `New.Floors.Size.GaugesDifferLe.hasMatrixSize_sub_one`: a bound on the whole space bounds the
  matrix `(x - 1) / r`.
* `New.Floors.Size.leadingMinor_mem_ofSize`, `New.Floors.Size.head_products_mem_ofSize`: the leading
  minors have bounded size.
* `New.Floors.Size.dual_mem_vecsOfSize`, `New.Floors.Size.hasMatrixSize_of_isHead`: short duals over
  a head, and bounds for the sizes of g and w_p⁻¹ g.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section Size

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A}

variable {c i j : ℕ} [IsHermitianUnit T.splitGram] {s g x : T.G} {a : Fin 𝔰.ϱ} {p : ℕ → Aˣ}
  {r : Aˣ} {S : Size T}

namespace Size

/-- Let the isometries `ξ` and `ξ'` change each frame vector of index below `l` by a combination of
the earlier ones (`partialUnitriangularGroup l`). If all entries of `ξ g` and `ξ' γ⁻¹ g` have size 1
(size i: in `S.ofSize i`), then the leading minors of order `j ≤ l` of `T.frameGram γ`, the matrix
of the products ⟨f_a, γ f_b⟩ of the `𝔰.n = ϱ + 1` frame vectors f_a, have size `9 * 𝔰.n`. -/
theorem leadingMinor_mem_ofSize {l : ℕ} {γ g ξ ξ' : T.G} (hξ : ξ ∈ partialUnitriangularGroup l)
    (hξ' : ξ' ∈ partialUnitriangularGroup l)
    (hg : S.HasMatrixSize 1 (↑(ξ * g) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hγg : S.HasMatrixSize 1 (↑(ξ' * (γ⁻¹ * g)) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram γ) j ∈ S.ofSize (9 * 𝔰.n) := by
  -- The element `x = (ξ g) (ξ' γ⁻¹ g)⁻¹ = ξ γ ξ'⁻¹` has size 7, and `T.frameGram x` has the same
  -- leading minors of order at most `l` as `T.frameGram γ`.
  let x : T.G := ξ * g * (ξ' * (γ⁻¹ * g))⁻¹
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x
  have h_size : S.HasMatrixSize 7 X := hg.mul hγg.inv
  have h_minor : leadingMinor (T.frameGram γ) j = leadingMinor (T.frameGram X) j := by
    have hx : ξ⁻¹ * x * ξ' = γ := by simp [x, mul_assoc]
    rw [← leadingMinor_frameGram_partialUnitriangularGroup_mul hξ hξ' x hj, hx]
  -- In `J x`, with `J = T.splitGram`, the row of `e_a` is the row of `e*_a` in `x`.
  have h_row (i k : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
      (T.splitGram * X) i k = X (oppositeIndex i) k :=
    splitGram_mulVec_apply (e := fun m ↦ X m k) i hi
  have h_all : S.HasMatrixSize 9 (T.splitGram * X) := hasMatrixSize_splitGram.mul h_size
  rw [h_minor, leadingMinor]
  obtain ⟨_ | j, hj_lt⟩ := j
  · rw [det_isEmpty]
    exact (S.zero_one_mem_ofSize _).right
  -- All rows of the minor but the last belong to vectors `e_a`, `a < ϱ`.
  have hj_le : j ≤ 𝔰.ϱ := by lia
  refine mem_ofSize_mono (i := 9 * (j + 1)) ?_ (by lia)
  refine det_mem_ofSize_of_last_row _ hj_le (fun a b ↦ ?_) fun b ↦ h_all _ _
  rw [submatrix_apply, submatrix_apply, frameGram, submatrix_apply,
    h_row _ _ (floorOf_besselFrame.trans_lt (a.is_lt.trans_le hj_le))]
  exact h_size _ _

omit [IsHermitianUnit T.splitGram] in
/-- Let g, g' be isometries and r a self-adjoint unit of size 1. Write Y^(l) for the vectors
orthogonal to e_0, …, e_(l-1) modulo the span of these. Assume that the class of
e_a = `Pi.single (inl a) 1` in Y^(a) has lifts f, f' with g⁻¹ f and g'⁻¹ f' of size c. Assume also
that e_a has a short dual ζ in Y^(a): ⟨e_a, ζ⟩ = 1, and g⁻¹ ζ and (g⁻¹ ζ - g'⁻¹ ζ') / r have size c
for some lift ζ' of ζ. Suppose the lengths at g and g' differ by at most L^t modulo r on Y^(a+1):
each class [ω] with g⁻¹ ω of size i has a lift ω' with (g⁻¹ ω - g'⁻¹ ω') / r of size i + t. Then
they differ by at most L^(t + 4 c + 12) modulo r on Y^(a). -/
lemma GaugesDifferLe.of_succ {g' : T.G} {t : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) (hg : S.InducedLengthLe g a c (Pi.single (inl a) 1))
    (hg' : S.InducedLengthLe g' a c (Pi.single (inl a) 1)) (h_dual : S.HasShortDual r g g' a c)
    (h : S.GaugesDifferLe r g g' (a + 1) t) : S.GaugesDifferLe r g g' a (t + (4 * c + 12)) := by
  -- Write ω = α ζ + ω₀ with α = ⟨e_a, ω⟩, so that ω₀ is orthogonal to e_a. The class of ω₀ in
  -- Y^(a+1) has a lift ω₀' with g'⁻¹ ω₀' close to g⁻¹ ω₀ modulo r. Pairing with the dual ζ bounds
  -- μ / r, where μ is the coefficient of e_a in ω₀' - ω₀, and α ζ' + ω₀' - μ f' is the lift of ω,
  -- where f' is the short lift of e_a at g'.
  intro i ω hω hω_len
  obtain ⟨f, hf, hf_len⟩ : ∃ f, CongrBelow a (Pi.single (inl a) 1) f ∧ S.LengthLeAt g c f := hg
  obtain ⟨f', hf', hf'_len⟩ :
      ∃ f', CongrBelow a (Pi.single (inl a) 1) f' ∧ S.LengthLeAt g' c f' := hg'
  obtain ⟨ζ, hζ, hζ_one, hζ_len, ζ', hζ', hζ_agree⟩ : ∃ ζ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧
      S.LengthLeAt g c ζ ∧ S.AgreesModulo r g g' a c ζ := h_dual
  set α : A := ω (eStar a) with hα
  have hα_size : α ∈ S.ofSize (c + i + 3) := by
    have h_form : star (g⁻¹.val.val *ᵥ f) ⬝ᵥ T.splitGram *ᵥ g⁻¹.val.val *ᵥ ω = α := by
      rw [U.form_mulVec_mulVec, hf.form_eq_left hω a.is_lt.le]
      simp [hα]
    rw [← h_form]
    exact form_mem_ofSize hf_len hω_len
  set ω₀ : 𝔰.BesselIndex → A := ω - α • ζ with hω₀
  have hω₀_orth : IsOrthogonalBelow (a + 1) ω₀ := fun b hb ↦ by
    obtain hb | hb := Nat.lt_succ_iff_lt_or_eq.1 hb
    · simp [hω₀, hω b hb, hζ b hb]
    · simp [hω₀, hα, Fin.ext hb, hζ_one]
  have hω₀_len : S.LengthLeAt g (c + i + 3 + c + 1) ω₀ := by
    simpa only [LengthLeAt, hω₀, mulVec_sub, mulVec_smul] using
      sub_mem_vecsOfSize (mem_vecsOfSize_mono hω_len) (smul_mem_vecsOfSize hα_size hζ_len)
  obtain ⟨ω₀', hω₀', hω₀_agree⟩ : S.AgreesModulo r g g' (a + 1) (c + i + 3 + c + 1 + t) ω₀ :=
    h _ ω₀ hω₀_orth hω₀_len
  set μ : A := ω₀' (inl a) - ω₀ (inl a) with hμ
  have hμ_size : r⁻¹.val * μ ∈ S.ofSize (c + (c + i + 3 + c + 1 + t) + 6) := by
    rw [hμ, ← hω₀'.form_sub_form (T := T) hω₀_orth hζ hζ_one hζ', ← U.form_mulVec_mulVec g'⁻¹,
      ← U.form_mulVec_mulVec g⁻¹ ζ]
    exact form_sub_form_mem_ofSize hr_star hr_size hζ_len hζ_agree (mem_vecsOfSize_mono hω₀_len)
      hω₀_agree
  refine ⟨α • ζ' + (ω₀' - μ • f'), fun k hk ↦ ?_, ?_⟩
  · rw [Pi.add_apply, hω₀'.sub_smul hf' k hk]
    simp [hω₀, hζ' k hk]
  · set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g⁻¹.val.val
    set M' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := g'⁻¹.val.val
    have h_terms : r⁻¹.val • (M *ᵥ ω - M' *ᵥ (α • ζ' + (ω₀' - μ • f'))) =
        r⁻¹.val • (M *ᵥ ω₀ - M' *ᵥ ω₀') -
          (-α • r⁻¹.val • (M *ᵥ ζ - M' *ᵥ ζ') - (r⁻¹.val * μ) • M' *ᵥ f') := by
      simp only [hω₀, mulVec_add, mulVec_sub, mulVec_smul]
      module
    have h_dual_term : -α • r⁻¹.val • (M *ᵥ ζ - M' *ᵥ ζ') ∈ S.vecsOfSize (c + i + 3 + c) :=
      smul_mem_vecsOfSize (neg_mem_ofSize hα_size) hζ_agree
    have h_frame_term :
        (r⁻¹.val * μ) • M' *ᵥ f' ∈ S.vecsOfSize (c + (c + i + 3 + c + 1 + t) + 6 + c) :=
      smul_mem_vecsOfSize hμ_size hf'_len
    rw [h_terms]
    exact mem_vecsOfSize_mono (sub_mem_vecsOfSize (mem_vecsOfSize_mono hω₀_agree)
      (sub_mem_vecsOfSize (mem_vecsOfSize_mono h_dual_term) h_frame_term))

omit [IsHermitianUnit T.splitGram] in
/-- Let g, g' be isometries, r a self-adjoint unit of size 1 and j ≤ ϱ. For each a < j, let the
class of e_a = `Pi.single (inl a) 1` in Y^(a) have lifts f, f' with g⁻¹ f and g'⁻¹ f' of size c. Let
e_a also have a short dual ζ in Y^(a): ⟨e_a, ζ⟩ = 1, and g⁻¹ ζ and (g⁻¹ ζ - g'⁻¹ ζ') / r have size c
for some lift ζ' of ζ. Suppose the lengths at g and g' differ by at most L^t modulo r on Y^(j): each
class [ω] with g⁻¹ ω of size i has a lift ω' with (g⁻¹ ω - g'⁻¹ ω') / r of size i + t. Then they
differ by at most L^(t + (4 c + 12) j) modulo r on Y^(0), the whole space. -/
lemma GaugesDifferLe.on_whole_space_of_hasShortDual {g' : T.G} {t : ℕ} (hr_star : star r.val = r)
    (hr_size : ↑r ∈ S.ofSize 1) (hj : j ≤ 𝔰.ϱ)
    (hg : ∀ a : Fin 𝔰.ϱ, a.val < j → S.InducedLengthLe g a c (Pi.single (inl a) 1))
    (hg' : ∀ a : Fin 𝔰.ϱ, a.val < j → S.InducedLengthLe g' a c (Pi.single (inl a) 1))
    (h_dual : ∀ a : Fin 𝔰.ϱ, a.val < j → S.HasShortDual r g g' a c)
    (h : S.GaugesDifferLe r g g' j t) : S.GaugesDifferLe r g g' 0 (t + (4 * c + 12) * j) := by
  induction j generalizing t with
  | zero => simpa using h
  | succ j ih =>
    lift j to Fin 𝔰.ϱ using hj
    have hj_lt : j.val < j.val + 1 := j.val.lt_succ_self
    have h_step : S.GaugesDifferLe r g g' j (t + (4 * c + 12)) :=
      h.of_succ hr_star hr_size (hg j hj_lt) (hg' j hj_lt) (h_dual j hj_lt)
    rw [show t + (4 * c + 12) * (j.val + 1) = t + (4 * c + 12) + (4 * c + 12) * j.val by ring]
    exact ih j.is_lt.le (fun a ha ↦ hg a (ha.trans hj_lt)) (fun a ha ↦ hg' a (ha.trans hj_lt))
      (fun a ha ↦ h_dual a (ha.trans hj_lt)) h_step

/-- Let g, x be isometries and r a unit with star r = r. Suppose `S.GaugesDifferLe r g (g * x) 0 i`:
the lengths at g and g x differ by at most L^i modulo r on the whole space. Then r⁻¹ • (x - 1) has
size i + 4. Size i means entries in `S.ofSize i`, for the scale L of `S`. -/
lemma GaugesDifferLe.hasMatrixSize_sub_one (hr_star : star r.val = r)
    (h : S.GaugesDifferLe r g (g * x) 0 i) :
    S.HasMatrixSize (i + 4) (r⁻¹.val • ((x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) - 1)) := by
  -- On the whole space a class has one lift, so the columns of g give those of (1 - x⁻¹) / r. The
  -- matrix (x - 1) / r is the adjoint, for the form, of N = (x⁻¹ - 1) / r.
  set N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := r⁻¹.val • (x⁻¹.val.val - 1) with hN
  have h_col (k n : 𝔰.BesselIndex) : N n k ∈ S.ofSize i := by
    set ω : 𝔰.BesselIndex → A := g.val.val *ᵥ Pi.single k 1 with hω
    have hω_len : S.LengthLeAt g 0 ω := lengthLeAt_mulVec_iff.mpr (single_mem_vecsOfSize k)
    obtain ⟨ω', h_congr, h_agree⟩ : S.AgreesModulo r g (g * x) 0 (0 + i) ω :=
      h 0 ω (fun b hb ↦ absurd hb b.val.not_lt_zero) hω_len
    obtain rfl : ω = ω' := funext fun m ↦ (h_congr m (Nat.zero_le _)).symm
    have h_entry : N n k = -(r⁻¹.val • (g⁻¹.val.val *ᵥ ω - (g * x)⁻¹.val.val *ᵥ ω)) n := by
      simp only [hN, hω, mulVec_mulVec]
      simp [mul_sub, Matrix.mul_assoc]
    rw [h_entry, ← zero_add i]
    exact neg_mem_ofSize (h_agree n)
  have h_adj : T.splitGram * (r⁻¹.val • (x.val.val - 1)) = Nᴴ * T.splitGram := by
    have h_inv : T.splitGram * x.val.val = x⁻¹.val.valᴴ * T.splitGram := by
      simpa only [inv_inv] using U.form_mul_inv_eq x⁻¹
    simp [hN, hr_star, ← inverse_star_unit, h_inv, mul_sub, Matrix.sub_mul]
  exact fun a b ↦ adjoint_apply_mem_ofSize h_adj a b fun n _ k ↦ h_col k n

/-- A bound by Cramer's rule. Let K be a set of isometries of the form (elements of `T.G`) whose
entries all have size 1, and let a < j ≤ ϱ, where ϱ is the number of hyperbolic pairs e_b, e*_b. Let
s ∈ R^(j) with s g ∈ K, and let η w_p⁻¹ g ∈ K for some η ∈ R^(j). Then p₀ ⋯ p_a times the i-th entry
of the column s e*_a has size 8 ϱ. -/
lemma head_prod_mul_dual_mem_ofSize {S : Size T} {K : Set T.G} {j : ℕ} {p : ℕ → Aˣ} {s g : T.G}
    {a : Fin 𝔰.ϱ}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs : s ∈ partialUnitriangularGroup j) (hsK : s * g ∈ K) (ha : a.val < j) (i : 𝔰.BesselIndex) :
    (∏ b ∈ Finset.range (a + 1), p b).val *
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (8 * 𝔰.ϱ) := by
  -- Take the rows e*_b (b < a) and i, and the columns e_d (d ≤ a), of s w_p η⁻¹. This block has
  -- size 7, being part of (s g) (η w_p⁻¹ g)⁻¹, and its determinant is the given product.
  obtain ⟨η, hη, hηK⟩ := h_near
  let c : Fin (a + 1) → Fin 𝔰.ϱ := Fin.castLE a.is_lt
  let R (b : Fin (a + 1)) : 𝔰.BesselIndex := if b = .last a then i else eStar (c b)
  let Z : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    (s * weylElem j p * η⁻¹).val.val.submatrix R fun d ↦ inl (c d)
  have Z_size : S.HasMatrixSize 7 Z := fun b d ↦ by
    simpa [Z, Matrix.mul_assoc] using (hK hsK).mul (hK hηK).inv (R b) (inl (c d))
  -- Z = L C, where L is the same block of s w_p (w_p sends e_d to p d e*_d) and C is the block of
  -- η⁻¹ on e_0, …, e_a. L is lower triangular, C is unitriangular since η⁻¹ ∈ R^(j).
  let L : Matrix (Fin (a + 1)) (Fin (a + 1)) A := of fun b d ↦ s.val.val (R b) (eStar (c d)) * p d
  let C : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    η⁻¹.val.val.submatrix (fun b ↦ inl (c b)) fun d ↦ inl (c d)
  have column (m : 𝔰.BesselIndex) (d : Fin (a + 1)) (hm : d ≤ level m) :
      η⁻¹.val.val m (inl (c d)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) m (inl (c d)) :=
    mem_partialUnitriangularGroup.mp (inv_mem hη) m _ hm (by simp [c, ha, level, val_lt_of_le])
  have det_C : C.det = 1 := det_eq_one_of_unitriangular (lev := id) fun b d hbd ↦
    (column (inl (c b)) d hbd).trans (by simp [c, Matrix.one_apply])
  have Z_eq : Z = L * C := by
    ext b d
    -- Rows other than e_0, …, e_a have level at least d, so the column e_d of η⁻¹ vanishes there.
    have h_zero (m : 𝔰.BesselIndex) (hm : m ∉ Set.range fun e ↦ inl (c e)) :
        η⁻¹.val.val m (inl (c d)) = 0 := by
      have h_level : ↑d ≤ level m := by
        obtain e | (e | e) := m
        · exact le_of_not_gt fun he ↦ hm ⟨⟨e, Nat.lt_trans he d.is_lt⟩, rfl⟩
        · exact (c d).is_lt.le
        · exact (c d).is_lt.le.trans (le_level_eStar e)
      rw [column m d h_level, one_apply_ne fun h_eq ↦ hm ⟨d, h_eq.symm⟩]
    have h_weyl (e : Fin (a + 1)) : (s * weylElem j p).val.val (R b) (inl (c e)) = L b e := by
      have he_lt : e.val < j ∧ e.val < 𝔰.ϱ := by lia
      simp [L, mul_apply, c, he_lt, weylElem, weylOn, level]
    calc Z b d = ∑ m, (s * weylElem j p).val.val (R b) m * η⁻¹.val.val m (inl (c d)) := by
          simp only [Z, submatrix_apply, Subgroup.coe_mul, Units.val_mul, mul_apply]
      _ = ∑ e, (s * weylElem j p).val.val (R b) (inl (c e)) * C e d :=
          (sum_of_injective _ (inl_injective.comp (Fin.castLE_injective _)) _ _
            (fun m hm ↦ by rw [h_zero m hm, mul_zero]) fun _ ↦ rfl).symm
      _ = (L * C) b d := by simp only [h_weyl, mul_apply]
  -- The row of s at e*_b agrees with that of 1 outside the columns e*_d, d < b; so L is lower
  -- triangular, with p b on the diagonal for b < a.
  have s_row (b d : Fin (a + 1)) (hbd : b ≤ d) :
      s.val.val (eStar (c b)) (eStar (c d)) = if b = d then 1 else 0 := by
    have hb : (c b).val < j := (Nat.le_of_lt_succ b.is_lt).trans_lt ha
    have h_ne (e : Fin 𝔰.ϱ) (he : e < c b) : (eStar (c d) : 𝔰.BesselIndex) ≠ eStar e := by
      simpa using (he.trans_le (show c b ≤ c d from hbd)).ne'
    rw [partialUnitriangularGroup_apply_eStar hs hb _ h_ne]
    simp [c, Matrix.one_apply]
  have L_lower : L.BlockTriangular OrderDual.toDual := fun b d (hbd : b < d) ↦ by
    simp [L, R, Fin.ne_last_of_lt hbd, s_row b d hbd.le, hbd.ne]
  have L_diag (b : Fin a) : L b.castSucc b.castSucc = p b := by simp [L, R, s_row]
  have L_last : L (.last a) (.last a) = s.val.val i (eStar a) * p a := by simp [L, R, c, castLE]
  have det_Z : Z.det = (∏ b ∈ Finset.range (a + 1), p b).val * s.val.val i (eStar a) := by
    rw [det_eq_of_eq_mul_det_one C det_C Z_eq, det_of_isLowerTriangular _ L_lower,
      prod_univ_castSucc, L_last, prod_range_succ, prod_range]
    simp only [L_diag, Units.val_mul, Units.coe_prod]
    ring
  rw [← det_Z]
  exact mem_ofSize_mono (det_mem_ofSize Z a.is_lt Z_size)

/-- The leading minors at a Weyl element have bounded size. Let `K` be a set of isometries whose
matrices have size 1, and let j ≤ ϱ. Let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s
g ∈ K. Then the products p₀ ⋯ p_(l-1), l ≤ j, which are the leading minors of `T.frameGram w_p`,
have size 9 n, where n = `𝔰.n` = ϱ + 1. -/
lemma head_products_mem_ofSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) :
    ∀ l : ℕ, l ≤ j → (↑(∏ a ∈ Finset.range l, p a) : A) ∈ S.ofSize (9 * 𝔰.n) := by
  intro l hl
  obtain ⟨η, hη, hηK⟩ := h_near
  obtain ⟨hs, hsK⟩ := hs_near
  rw [← leadingMinor_frameGram_weylElem (T := T) hj p (j := ⟨l, by lia⟩) hl]
  exact leadingMinor_mem_ofSize hs hη (hK hsK) (hK hηK) hl

/-- A bound for s e*_a, by Cramer's rule. Let `K` be a set of isometries whose matrices have size 1,
and let a < j ≤ ϱ. Let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s g ∈ K. Let `p` be
a head: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. Then all entries of the
vector s e*_a have size 8 ϱ + 1. -/
lemma dual_mem_vecsOfSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p) (ha : a < j) :
    (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (eStar a) 1 ∈
      S.vecsOfSize (8 * 𝔰.ϱ + 1) := by
  intro i
  obtain ⟨hs, hsK⟩ := hs_near
  set M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := ↑s
  set P : Aˣ := ∏ b ∈ Finset.range (a + 1), p b
  have hP_inv : P⁻¹.val ∈ S.ofSize 1 := hp (a + 1) ha
  have h_cramer : P.val * M i (eStar a) ∈ S.ofSize (8 * 𝔰.ϱ) :=
    head_prod_mul_dual_mem_ofSize hK hj h_near hs hsK ha i
  have h_entry : (M *ᵥ Pi.single (eStar a) 1) i = P⁻¹.val * (P.val * M i (eStar a)) := by simp
  rw [h_entry, add_comm (8 * 𝔰.ϱ)]
  exact S.mul_mem_ofSize hP_inv h_cramer

/-- The entries of a head and of the dual vectors have bounded size. Let `K` be a set of isometries
whose matrices have size 1, and let a < j ≤ ϱ. With R^(j) = `partialUnitriangularGroup j` and the
Weyl element w_p = `weylElem j p`, let η w_p⁻¹ g ∈ K for some η ∈ R^(j), and let s ∈ R^(j) with s g
∈ K. Let `p` be a head: the inverses of the products p₀ ⋯ p_(l-1), l ≤ j, have size 1. Then p_a, its
inverse and the entries of the column s e*_a have size 10 n, where n = `𝔰.n` = ϱ + 1. -/
lemma head_entries_mem_ofSize {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p) (ha : a < j) :
    (p a : A) ∈ S.ofSize (10 * 𝔰.n) ∧
    (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * 𝔰.n) ∧
    ∀ i : 𝔰.BesselIndex,
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (10 * 𝔰.n) := by
  -- Both p a and its inverse are quotients of two consecutive products p₀ ⋯ p_(l-1).
  let P (l : ℕ) : Aˣ := ∏ b ∈ Finset.range l, p b
  have h_quot {l m : ℕ} (hl : l ≤ j) (hm : m ≤ j) : ((P l)⁻¹ * P m).val ∈ S.ofSize (10 * 𝔰.n) :=
    mem_ofSize_mono (S.mul_mem_ofSize (hp l hl)
      (head_products_mem_ofSize hK hj h_near hs_near m hm))
  have h_succ : P (a + 1) = P a * p a := prod_range_succ p a
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [h_succ, inv_mul_cancel_left] using h_quot ha.le ha
  · simpa only [h_succ, _root_.mul_inv_rev, inv_mul_cancel_right] using h_quot ha ha.le
  · simpa using mem_ofSize_mono (j := 10 * 𝔰.n) (dual_mem_vecsOfSize hK hj h_near hs_near hp ha i)

omit [IsHermitianUnit T.splitGram] in
/-- If p_a and its inverse have size i for all a < j with a < ϱ, then the inverse of the Weyl
element w_p = `weylElem j p` has size i: its entries are 0, 1, star p_a and p_a⁻¹. -/
lemma hasMatrixSize_weylElem_inv (hp : ∀ a : Fin 𝔰.ϱ, a < j → (p a : A) ∈ S.ofSize i)
    (hp_inv : ∀ a : Fin 𝔰.ϱ, a < j → (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize i) :
    S.HasMatrixSize i (((weylElem j p)⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  intro k m
  obtain ⟨h_zero, h_one⟩ := S.zero_one_mem_ofSize i
  by_cases hm : floorOf m < j ∧ floorOf m < 𝔰.ϱ
  · obtain ⟨hmj, hmϱ⟩ := hm
    have h_entry : (weylElem j p : T.G)⁻¹.val.val k m =
        if k = oppositeIndex m then
          if level m < 𝔰.ϱ then star (p (floorOf m)).val else (p (floorOf m))⁻¹.val
        else 0 := by
      simp [weylElem, weylOn, hmj, hmϱ]
    rw [h_entry]
    split_ifs
    exacts [star_mem_ofSize (hp ⟨_, hmϱ⟩ hmj), hp_inv ⟨_, hmϱ⟩ hmj, h_zero]
  · rw [show (weylElem j p : T.G)⁻¹.val.val k m = if k = m then 1 else 0 by
      simp [weylElem, weylOn, hm]]
    split_ifs
    exacts [h_one, h_zero]

/-- Let j ≤ ϱ and let the isometry s lie in R^(j) = `partialUnitriangularGroup j` and in
`unipotentBelow j`. If the columns s e*_a, a < j, have size d, then s⁻¹ has size (4 (d + 1) + 12)
j + 5. -/
lemma hasMatrixSize_inv_of_mem_unipotentBelow {d : ℕ} (hj : j ≤ 𝔰.ϱ)
    (hs : s ∈ partialUnitriangularGroup j) (hs_unip : s ∈ unipotentBelow j)
    (h_col : ∀ a : Fin 𝔰.ϱ, a < j → ∀ i : 𝔰.BesselIndex,
      (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize d) :
    S.HasMatrixSize ((4 * (d + 1) + 12) * j + 5)
      ((s⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  -- Compare the gauges at 1 and at 1 * s⁻¹. They agree on Y^(j), where s acts as 1, and the e*_a
  -- are short duals as the columns s e*_a have size d. This bounds s⁻¹ - 1.
  set c : ℕ := d + 1
  have h_top : S.GaugesDifferLe 1 (1 : T.G) (1 * s⁻¹) j 0 := by
    intro i ω hω _
    refine ⟨s⁻¹.val.val *ᵥ ω, hω.congrBelow_mulVec (inv_mem hs_unip), ?_⟩
    simp [vecsOfSize, zero_one_mem_ofSize]
  have h_lift (a : Fin 𝔰.ϱ) (ha : a.val < j) :
      S.InducedLengthLe (1 * s⁻¹) a c (Pi.single (inl a) 1) := by
    refine ⟨(1 * s⁻¹).val.val *ᵥ Pi.single (inl a) 1, fun k hk ↦ ?_,
      lengthLeAt_mulVec_iff.2 (single_mem_vecsOfSize (inl a))⟩
    simpa [Matrix.one_apply, Pi.single_apply] using
      mem_partialUnitriangularGroup.1 (inv_mem hs) k (inl a) hk (.inl ⟨ha, ha⟩)
  have h_dual (a : Fin 𝔰.ϱ) (ha : a.val < j) : S.HasShortDual 1 (1 : T.G) (1 * s⁻¹) a c := by
    have h_diff : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (eStar a) 1 -
        s.val.val *ᵥ Pi.single (eStar a) 1 ∈ S.vecsOfSize c := by
      rw [one_mulVec, mulVec_single_one]
      exact sub_mem_vecsOfSize (single_mem_vecsOfSize (eStar a)) (h_col a ha)
    exact ⟨Pi.single (eStar a) 1, fun b hb ↦ Pi.single_eq_of_ne (by grind) 1, by simp,
      lengthLeAt_one_iff.2 (single_mem_vecsOfSize (eStar a)), Pi.single (eStar a) 1, .refl _ _,
      by simpa using h_diff⟩
  have h_differ : S.GaugesDifferLe 1 (1 : T.G) (1 * s⁻¹) 0 (0 + (4 * c + 12) * j) :=
    h_top.on_whole_space_of_hasShortDual (by simp) (S.zero_one_mem_ofSize 1).right hj
      (fun a _ ↦ ⟨_, .refl _ _, lengthLeAt_one_iff.2 (single_mem_vecsOfSize (inl a))⟩) h_lift h_dual
  have h_one_sub : S.HasMatrixSize ((4 * c + 12) * j + 4) (1 - s⁻¹.val.val) := fun a b ↦ by
    simpa using neg_mem_ofSize (h_differ.hasMatrixSize_sub_one (by simp) a b)
  simpa only [sub_sub_cancel] using HasMatrixSize.one.sub h_one_sub

/-- Let `K` be a set of isometries whose matrices have size 1, and let j ≤ ϱ. Let η w_p⁻¹ g ∈ K for
some η ∈ R^(j), and let s ∈ R^(j) with s g ∈ K. Let `p` be a head: the inverses of the products p₀ ⋯
p_(l-1), l ≤ j, have size 1. If s also lies in `unipotentBelow j`, then g has size 60 n² and w_p⁻¹ g
has size 99 n², with n = `𝔰.n` = ϱ + 1. -/
lemma hasMatrixSize_of_isHead {K : Set T.G}
    (hK : ∀ ⦃x : T.G⦄, x ∈ K → S.HasMatrixSize 1 (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hj : j ≤ 𝔰.ϱ)
    (h_near : ∃ η : T.G, η ∈ partialUnitriangularGroup j ∧ η * ((weylElem j p)⁻¹ * g) ∈ K)
    (hs_near : s ∈ partialUnitriangularGroup j ∧ s * g ∈ K) (hp : S.IsHead j p)
    (hs_unip : s ∈ unipotentBelow j) :
    S.HasMatrixSize (60 * 𝔰.n ^ 2) (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) ∧
    S.HasMatrixSize (99 * 𝔰.n ^ 2)
      (((weylElem j p)⁻¹ * g : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
  -- Write g = s⁻¹ (s g). The columns s e*_a bound s⁻¹, and the entries of p bound w_p⁻¹.
  have h_entries (a : Fin 𝔰.ϱ) (ha : a < j) :
      (p a : A) ∈ S.ofSize (10 * 𝔰.n) ∧ (((p a)⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * 𝔰.n) ∧
        ∀ i, (s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (eStar a) ∈ S.ofSize (10 * 𝔰.n) :=
    head_entries_mem_ofSize hK hj h_near hs_near hp ha
  choose h_p h_p_inv h_col using h_entries
  obtain ⟨hs, hsK⟩ := hs_near
  have h_g : S.HasMatrixSize (60 * 𝔰.n ^ 2) (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by
    have h_prod : S.HasMatrixSize ((4 * (10 * 𝔰.n + 1) + 12) * j + 5 + 1 + 1)
        ((s⁻¹ * (s * g) : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :=
      (hasMatrixSize_inv_of_mem_unipotentBelow hj hs hs_unip h_col).mul (hK hsK)
    rw [inv_mul_cancel_left] at h_prod
    -- The size is rounded up using j ≤ ϱ.
    exact h_prod.mono (by nlinarith)
  exact ⟨h_g, ((hasMatrixSize_weylElem_inv h_p h_p_inv).mul h_g).mono (by nlinarith)⟩

end Size

end Size

end New.Floors

end
end GRHReadable
end


