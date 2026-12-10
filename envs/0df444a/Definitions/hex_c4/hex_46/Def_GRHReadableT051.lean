-- Prove2me | Definitions.hex_c4.hex_46.Def_GRHReadableT051
-- name    : GRHReadableT051
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:17:16.241546+00:00
-- url     : https://prove2.me/theorems/c4466d66-f8c0-5f49-92ff-d4bbaae9c2be
-- title:
--   Definitions bundle GRHReadableT051 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 185 declarations of that development: 33 definitions, 7 inductive types or structures, 3 instances and 142 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.InducesOn`, `GRHReadable.New.DiscreteSeries.IsExpansion`, `GRHReadable.New.DiscreteSeries.IsLaplaceDatum`, `GRHReadable.New.DiscreteSeries.IsPosition`, `GRHReadable.New.DiscreteSeries.IsStationary`, `GRHReadable.New.DiscreteSeries.IsSteep`, `GRHReadable.New.DiscreteSeries.LowersFlag`, `GRHReadable.New.DiscreteSeries.coordProj`, `GRHReadable.New.DiscreteSeries.crossPart`, `GRHReadable.New.DiscreteSeries.crossTrace`, `GRHReadable.New.DiscreteSeries.crossTraceSum`, `GRHReadable.New.DiscreteSeries.expMinor`, `GRHReadable.New.DiscreteSeries.formAdjoint`, `GRHReadable.New.DiscreteSeries.initCols`, `GRHReadable.New.DiscreteSeries.logMinorQuadratic`, `GRHReadable.New.DiscreteSeries.logMinorRemainder`, `GRHReadable.New.DiscreteSeries.logOneAdd`, `GRHReadable.New.DiscreteSeries.scaleCross`, `GRHReadable.New.DiscreteSeries.subOnePair`, `GRHReadable.New.Floors.FloorGroups.floorVolume`, `GRHReadable.New.Floors.IntegralPlace`, `GRHReadable.New.Floors.IntegralPlace.classGaussSum`, `GRHReadable.New.Floors.IntegralPlace.contentIndex`, `GRHReadable.New.Floors.IntegralPlace.intUnits`, `GRHReadable.New.Floors.IntegralPlace.integers`, `GRHReadable.New.Floors.IntegralPlace.latticeMultiple`, `GRHReadable.New.Floors.IntegralPlace.residueClass`, `GRHReadable.New.Floors.ascConv`, `GRHReadable.New.HCParam.laplaceIntegrand`, `GRHReadable.New.HCParam.phase`, `GRHReadable.New.IsBoundedDualBasis`, `GRHReadable.New.Shape.frameCols`, `GRHReadable.New.characterKernel`, `GRHReadable.New.conductorIdeal`, `GRHReadable.New.finitePartGL`, `GRHReadable.New.formDual`, `GRHReadable.New.formDualOff`, `GRHReadable.New.idealZeta`, `GRHReadable.New.normOneLatticeVectors`, `GRHReadable.New.projectionOff`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.Reduction.FiniteVolume`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.General.LinearAlgebra.MatricesNearIdentity`, `Lib.General.LinearAlgebra.MinorProducts`, `Lib.PadicHodge.ArtinSchreierSequence`, `Lib.PadicHodge.Kisin.KummerChartExistence`, `Lib.SiegelWeil.Mass`, `Lib.SiegelWeil.OneVector.ClassGaussSums`, `Lib.SiegelWeil.OneVector.FinitePlaceDensity`, `Lib.SiegelWeil.OneVector.ResidueClasses`, `Lib.SiegelWeil.OneVector.SemilocalDensityBounds`, `Lib.SiegelWeil.OneVector.StandardQuadrics`, `Lib.Weil.Construction.AdelicRepresentation`, `New.Appendix.DiscreteSeries.MinorSecondOrder`, `New.Appendix.DiscreteSeries.Positions`, `New.Appendix.DiscreteSeries.SteepParameters`, `New.Spanning.Bessel.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT033`, `GRHReadableT034`, `GRHReadableT035` and `GRHReadableT036` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_ad.hex_90.Def_GRHReadableT033
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_8a.hex_df.Def_GRHReadableT036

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

section RhoArithmetic

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

attribute [local grind .] _root_.GRHReadable.New.two_mul_lowestKType
/-- If `l = 2λ` is a parameter of gap `h` for the signs `ε` (distinct entries congruent to `n - 1`
mod 2, those at indices with different signs at least `2h` apart) and `|l a| ≤ L` for all `a`,
then every entry of `Λ = New.HCParam.lowestKType l`, the vector `λ + ρ - 2ρ_c`, satisfies
`|Λ a| ≤ L + n`, where `n` is the number of indices. -/
theorem abs_lowestKType_le (hg : l.HasGap h) {L : ℕ} (hL : ∀ a : n, |l a| ≤ L) (a : n) :
    |l.lowestKType a| ≤ ↑(L + Fintype.card n) := by
  -- Twice `|Λ a|` is at most `|l a|` plus two terms `|twoRho l r a| ≤ n`.
  have h_two : 2 * l.lowestKType a = l a + twoRho l (fun a b : n ↦ ε a ≠ ε b) a -
      twoRho l (fun a b : n ↦ ε a = ε b) a := two_mul_lowestKType hg a
  have h_ne : |twoRho l (fun a b : n ↦ ε a ≠ ε b) a| ≤ Fintype.card n := abs_twoRho_le _ a l
  have h_eq : |twoRho l (fun a b : n ↦ ε a = ε b) a| ≤ Fintype.card n := abs_twoRho_le _ a l
  grind [hL a]

end New

end RhoArithmetic

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of principal minors, Fischer's inequality and the Cauchy–Binet formula

For an integer vector `w` and an invertible complex matrix `x`, m_w(x) = `New.weightMinors w x` is
the product over all integers `t` of the principal minors `New.principalMinor` of `x` on
`{i | t ≤ w i}`. The factors with `t ≤ 0` are divided by `x.det`. The file develops the calculus of
m_w and the closure properties of the invertible triangular matrices `New.IsBorelMatrix o`.

## Main definitions and results

* `New.weightMinors_eq_det_zpow_mul_prod`: the finite form `x.det ^ a * ∏_{a < t ≤ b}` of minors,
  when `a ≤ w ≤ b`.
* `New.fischer_det_inequality`: for a positive semidefinite matrix in 2×2 block form,
  |det z| ≤ |det z₁₁| · |det z₂₂|.
* `New.fischer_inequality`: for positive semidefinite z, the principal minor
  (`New.principalMinor`) on a disjoint union of two index sets is at most, in absolute value, the
  product of the two principal minors.
* `New.hadamard_det_inequality`: for positive semidefinite z, |det z| is at most the product of
  the |z_ii|.
* `New.det_mul_eq_sum_minors`: the Cauchy–Binet formula.
* `New.det_fromCols_eq_sum_minors`, `New.sum_norm_det_fromCols_sq_le`: the Laplace expansion along
  a block of columns and a bound for its complementary minors.
-/

/-!
## The products m_w of principal minors and invertible triangular matrices

The matrices with `New.IsBorelMatrix o` (invertible, `b i j = 0` when `o j < o i`) are closed under
products and inverses. For injective `o` their diagonal entries are non-zero and multiply.
-/

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

/-!
## Expansions in minors

The Cauchy–Binet formula and the Laplace expansion of a determinant along a block of columns, both
read off from the standard basis of an exterior power, and a bound for the complementary minors of
the Laplace expansion by the Cauchy–Binet formula and Hadamard's inequality.
-/

section MinorExpansions

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Set.powersetCard _root_.ComplexOrder

namespace New

variable {R I L N c : Type} [CommRing R] {k : ℕ}

/-- The determinant of the matrix with columns `(Y Z)`, made square by `e`, is an alternating form
in the `k` columns of `Y`. -/
lemma exists_alternatingMap_det_fromCols [Fintype L] [DecidableEq L] (e : L ≃ Fin k ⊕ c)
    (Z : Matrix L c R) :
    ∃ f : (L → R) [⋀^Fin k]→ₗ[R] R, ∀ Y : Matrix L (Fin k) R,
      ((fromCols Y Z).submatrix id e).det = f fun a : Fin k ↦ Y.col a := by
  -- The determinant `g` is an alternating form in columns indexed by `Fin k ⊕ c`. Curry it along
  -- this sum and evaluate the arguments indexed by `c` at the columns of `Z`.
  let g : (L → R) [⋀^Fin k ⊕ c]→ₗ[R] R := detRowAlternating.domDomCongr e
  let atZ : MultilinearMap R (fun _ : c ↦ L → R) R →ₗ[R] R :=
    { toFun φ := φ fun b ↦ Z.col b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let f : (L → R) [⋀^Fin k]→ₗ[R] R :=
    { atZ.compMultilinearMap g.toMultilinearMap.currySum with
      map_eq_zero_of_eq' v a b hab hne :=
        g.map_eq_zero_of_eq _ (i := .inl a) (j := .inl b) hab (by simpa using hne) }
  refine ⟨f, fun Y ↦ ?_⟩
  have h_rows : ((fromCols Y Z).submatrix id e)ᵀ =
      .of fun a ↦ Sum.elim (fun i ↦ Y.col i) (fun j ↦ Z.col j) (e a) := by
    ext a b
    cases h : e a <;> simp [h]
  change _ = g (Sum.elim (fun i ↦ Y.col i) fun j ↦ Z.col j)
  rw [← det_transpose, h_rows]
  rfl

/-- If `ι` and `t` together enumerate the rows, a determinant with unit columns on `ι` has the
modulus of the minor of `Z` on the rows `t`. -/
lemma norm_det_fromCols_one_submatrix [Fintype L] [DecidableEq L] [Fintype c] [DecidableEq c]
    (e : L ≃ Fin k ⊕ c) {ι : Fin k → L} {t : c → L} (h_bij : Function.Bijective (Sum.elim ι t))
    (Z : Matrix L c ℂ) :
    ‖((fromCols ((1 : Matrix L L ℂ).submatrix id ι) Z).submatrix id e).det‖ =
      ‖(Z.submatrix t id).det‖ := by
  -- After a permutation of the rows the matrix is block triangular.
  let ε : Fin k ⊕ c ≃ L := Equiv.ofBijective _ h_bij
  have h_block : (fromCols ((1 : Matrix L L ℂ).submatrix id ι) Z).submatrix id e =
      ((fromBlocks 1 (Z.submatrix ι id) 0 (Z.submatrix t id)).submatrix e e).submatrix
        (ε.symm.trans e.symm) id := by
    ext x y
    obtain ⟨x, rfl⟩ := ε.surjective x
    have h_eq (a : Fin k) : Sum.elim ι t x = ι a ↔ x = .inl a := h_bij.1.eq_iff (b := .inl a)
    simp only [submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    -- compare the four blocks: `x` is a row in `ι` or in `t`, and `y` a column of `1` or of `Z`
    cases x <;> cases h : e y <;> simp_all [ε, one_apply]
  rw [h_block, det_permute, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  simp [abs_unit_intCast]

end New

end MinorExpansions
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic reduction theory, Mahler's criterion and finite volume of the arithmetic quotient

This file develops reduction theory for `GL_n` over the adeles: every adelic frame `y` has a
rational basis `Y` such that `y⁻¹ Y` lies in one fixed compact set after its columns are scaled by
powers of `2` at the infinite places. For a hermitian space `V` (`New.Space`), a weighted Haar
measure on the adelic unitary group `G` computes integrals over `[G] = V.Γ \ G`.

## Main definitions and results

* `New.Core.exists_isCompact_profileBases`: one compact set `M` bounds a reduced basis at every `y`.
* `New.exists_isBoundedDualBasis`: Mahler's criterion for frames of forms that may vary. The
  criterion for the unitary group of one space is `New.Space.mahler_criterion` in
  `Lib.Adelic.Reduction.DefiniteClassSums`.
* `New.Space.quotMeasure`: for a space `V` with rational points `New.Space.Γ`, the measure
  `Subgroup.quotMeasure` on `G` for counting measure on `Γ`. It integrates `Γ`-invariant functions
  over `[G] = Γ \ G`.
* `New.Space.lintegral_encard_ne_top`: the count of rational `n × t` matrices is integrable over
  `V.Γ \ G` if `2 t < n`.
* `New.Space.isFiniteMeasure_quotMeasure`: finite volume, the case `t = 0`.

Notions from other files:
* `New.𝔸`: the ring `ℂ ^ f × 𝔸_f`, one copy of `ℂ` for each infinite place of `E` times the finite
  adeles. It is the adele ring of `E` when `E` is totally complex; `New.toAdele` embeds `E` in it.
* `New.ideleAbs`: the module (adelic absolute value) of an idele.
* `New.Core.twoAtInfinity`: the idele of `E` that is `2` at all infinite places and `1` at the
  finite places.
* `New.Core.profileBases M x y`: the `Y` in `GL_n(E)` with `y⁻¹ Y (D x)⁻¹ ∈ M`, where
  `D x = New.Core.dyadicDiag x` is diagonal with entries `twoAtInfinity E ^ x i`. The integer vector
  `x` is called the profile of such a basis.
* `New.Space`: a matrix `J` over `E` and a point `x` in `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at
  the infinite places, for signs `s`, and `1` at the finite places.

## Relation to the literature

Known results: reduction theory for adele groups (the compactness criterion of Mahler and Godement,
finite covolume) and Weil's convergence criterion. Finite volume is proved here only for unitary
groups over CM fields, by counting reduced bases, and Weil's criterion only when twice the number of
vectors is below the rank. The adelic Minkowski theorems come from
`Lib.Adelic.Reduction.MinkowskiTheorems`, with crude explicit constants. Source: A. Borel, Some
finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), 4.5-5.8; A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), Prop. 8;
Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

For the adelic points of unitary groups and their Haar measures, see
`Lib.Adelic.Unitary.WeakApproximation`.
-/

/-! ## Reduced rational bases in a compact set of adelic matrices -/

/-!
## Mahler's criterion for frames of varying forms

Let an adelic frame `y` of a rational form `J` have its Gram matrix in a compact set. Take the
basis dual to a reduced basis at `y` (`New.Core.exists_isCompact_profileBases`), with some of its
columns set to zero. This matrix is bounded at `y` and has one of finitely many Gram matrices
(`New.exists_isBoundedDualBasis`).
-/

section MahlerForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.Core _root_.GRHReadable.New.Core _root_.Units _root_.GRHReadable.Set _root_.Set

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite part of an invertible adelic matrix. -/
noncomputable abbrev finitePartGL (g : GL n (𝔸 E)) : GL n (𝔸f E) :=
  g.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))

/-- The basis `W` dual to `Y` for the form `J`, so that `Yᴴ J W = 1`. -/
noncomputable def formDual (J Y : GL n E) : GL n E := (star Y * J)⁻¹

variable (E) in
/-- The diagonal matrix with entry `0` at the indices in `s` and `1` at the others. -/
noncomputable def projectionOff (s : Finset n) : Matrix n n E :=
  diagonal fun i : n ↦ if i ∈ s then 0 else 1

/-- The basis dual to `Y` for the form `J`, with the columns indexed by `s` set to zero. -/
noncomputable def formDualOff (J Y : GL n E) (s : Finset n) : Matrix n n E :=
  (formDual J Y).val * projectionOff E s

/-- The columns of `Y` indexed by `s` span an isotropic subspace for `J`, and the basis `W` dual to
`Y` is bounded at the frame `y`: the finite part of `W⁻¹ y` lies in `Cf`, and the matrix `Z` made
from `W` by setting the columns indexed by `s` to zero has `y⁻¹ Z ∈ C` and `Zᴴ J Z ∈ F`. -/
structure IsBoundedDualBasis (F : Set (Matrix n n E)) (C : Set (Matrix n n (𝔸 E)))
    (Cf : Set (GL n (𝔸f E))) (J : GL n E) (y : GL n (𝔸 E)) (Y : GL n E) (s : Finset n) :
    Prop where
  /-- The columns of `Y` indexed by `s` span an isotropic subspace. -/
  isotropic : ∀ i ∈ s, ∀ j ∈ s, (Y.valᴴ * J.val * Y.val) i j = 0
  /-- The Gram matrix of the remaining dual columns lies in `F`. -/
  gram_mem : (formDualOff J Y s)ᴴ * J.val * formDualOff J Y s ∈ F
  /-- The remaining dual columns, in the coordinates of `y`, form a matrix in `C`. -/
  frame_mem : y⁻¹.val * (formDualOff J Y s).map toAdele ∈ C
  /-- The finite part of `W⁻¹ y`, for the whole dual basis `W`, lies in `Cf`. -/
  finitePart_mem : finitePartGL ((formDual J Y)⁻¹.map toAdele * y) ∈ Cf

end New

end MahlerForms

/-!
## Haar measure on the adelic unitary group and integration over [G]

The `volume` on the adelic unitary group `New.G` is a Haar measure: `G` is a product whose first
factor `GInf` carries a product (pi) Haar measure, and `volume` on `G` is the product measure.
-/

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- Witt's theorem. Let `J` be the matrix of `V`, and let `X` and `Y` be left invertible `n × m`
matrices over `E` with `Xᴴ J X = Yᴴ J Y`. Then `g X = Y` for some `g` in the unitary group of `J`
over `E`. -/
protected lemma witt {X Y : Matrix n m E} (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * V.J * X = Yᴴ * V.J * Y) :
    ∃ g : U V.J, (g : Matrix n n E) * X = Y :=
  witt exists_isUnit_sub_star V.conjTranspose_J (by simp) hX hY h_gram

/-! ### Sums, relabelling and moves -/

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mahler's criterion for hermitian spaces and class sums for definite spaces

For a hermitian space `V : New.Space E n s`, the rational unitary group embeds in the adelic unitary
group `New.G E s` with image `V.Γ`, and in its finite part with image `V.Γf`. Mahler's criterion
follows from short bases, whose Gram matrices take finitely many values. It gives compactness modulo
the rational points when all signs agree. For the signs `1`, it also gives finiteness of classes.
For such a space, the integral over `Γ \ G` of a suitable invariant function is then a class
sum. Here `K₀` is `New.stdLevel`, and `New.classSum` sums over the double cosets `Γf \ G_f / K` with
weights `1 / #(Γf ∩ g K g⁻¹)`.

## Main definitions and results

* `New.Space.mahler_criterion`: Mahler's criterion; the `g` of bounded height lie in `V.Γ * C` for
  one compact set `C`.
* `New.Space.isCocompact_of_definite`: if all signs agree, the adelic group is compact modulo
  `V.Γ`. `New.Space.isCocompact_Gamma` is the case of the signs `1`.
* `New.Space.isCocompact_finitePart`: for the signs `1`, the finite part of the group is
  compact modulo `V.Γf`.
* `New.Space.hasFiniteType_of_isLevel`: for the signs `1`, finitely many classes with finite
  stabilisers.
* `New.Space.integral_quotMeasure_eq_classSum`: take a space with signs `1` and a continuous, left
  `Γ`-invariant function on `G`. Suppose that its average over the infinite places is fixed under
  right translation by an open `K ≤ K₀`. Then its integral over `Γ \ G` is `[K₀ : K]⁻¹` times the
  class sum of this average. `New.Space.classIntegral_eq_integral` is the case of functions of the
  finite part.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), with s the signs, at the infinite places and 1 at the finite places.
* `New.Space.move`: the space `V.move g` is the space with the same J and the point x g; its lattice
  `baseLattice` is the lattice at `g`, and the norm of `archCoords u` is the length of u at `g`.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.IsLevel`: an open subgroup of `K₀`, with index `New.stdLevelIndex` in `K₀`.

## Relation to the literature

Known; see `Lib.Adelic.Reduction.FiniteVolume` and `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-!
## Mahler compactness, and finiteness of classes in the definite case

`V` is a matrix `J` over `E` with an adelic point `x`. `New.G E s` is the unitary group of the
standard form. `V.ratEmbed γ = x⁻¹ γ x` embeds `U(J)(E)` in it with image `V.Γ` (finite parts:
`V.Γf`), and `V.toRatCoords g = x g x⁻¹`.
-/

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- A level `K` (an open subgroup of `stdLevel E n`) has volume `1 / [stdLevel E n : K]`, as
`vol (stdLevel E n) = 1`. -/
lemma measureReal_eq_inv_stdLevelIndex (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    volume.real (K : Set (Gf E n)) = (stdLevelIndex K : ℝ)⁻¹ := by
  rw [measureReal_def, ← inter_eq_left.2 (SetLike.coe_subset_coe.2 hK.le),
    measure_inter_eq_inv_relIndex isCompact_stdLevel hK.isOpen volume volume_stdLevel,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

end FinitePart

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {W : Type*} [RCLike W]

namespace Space

/-- Let `f g` be the integral of `F` over `G_∞ × {g}` (`G_∞ = GInf E 1` is the group at the
infinite places), let the level `K` fix `f` under right translation (`rightStabilizer f`), and let
`u` be a finite point such that the indicator of `G_∞ × u K` times `F` is integrable. Then the
integral of `F` over `G_∞ × u K` is `[stdLevel E n : K]⁻¹ * f u`. -/
lemma integral_indicator_univ_prod_coset {F : G E (1 : n → ℤˣ) → W} {f : Gf E n → W}
    (hF_avg : ∀ g : Gf E n, ∫ x : GInf E (1 : n → ℤˣ), F (x, g) = f g)
    (K : Subgroup (Gf E n)) [hK : IsLevel K] (hf_stab : K ≤ rightStabilizer f) (u : Gf E n)
    (h_int : Integrable ((univ ×ˢ ((u * ·) '' (K : Set (Gf E n)))).indicator F)) :
    ∫ g : GInf E (1 : n → ℤˣ) × Gf E n, (univ ×ˢ ((u * ·) '' (K : Set (Gf E n)))).indicator F g =
      (stdLevelIndex K : W)⁻¹ * f u := by
  classical
  let Φ : G E (1 : n → ℤˣ) → W := (univ ×ˢ ((u * ·) '' K)).indicator F
  -- As `f` is constant on `u K`, the integral is `vol K * f u`.
  have h_slice (k : Gf E n) :
      ∫ x, Φ (x, u * k) = (K : Set (Gf E n)).indicator (fun _ ↦ f u) k := by
    by_cases hk : k ∈ K
    · simp [Φ, hk, hF_avg, hf_stab hk u]
    · simp [Φ, hk]
  calc ∫ g, Φ g = ∫ k, ∫ x, Φ (x, k) := integral_prod_symm _ h_int
    _ = ∫ k, ∫ x, Φ (x, u * k) := (integral_mul_left_eq_self _ u).symm
    _ = (stdLevelIndex K : W)⁻¹ * f u := by
      simp [h_slice, integral_indicator_const _ hK.isOpen.measurableSet,
        measureReal_eq_inv_stdLevelIndex, RCLike.real_smul_eq_coe_mul]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Mass
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Masses of definite hermitian lattices and ideal zeta bounds for adelic Gauss sums

The mass `New.mass E l` is the sum of `1 / #Aut` over the double cosets `Γ \ G_f / K₀` of the
definite space `New.stdSpace E (Fin l)`. Here `G_f` is the unitary group over the finite adeles, `Γ`
(`New.stdRatPoints`) its rational points, `K₀` (`New.stdLevel`) the stabiliser of the standard
lattice, and `New.classSum` the weighted sum over these double cosets. If `E` is stably unramified,
the class sum in rank `j + 1` of the number of vectors of norm `1` is the mass in rank `j`. The file
also bounds adelic Gauss sums, integrated over the characters, by a value of the ideal zeta function
of a ring.

## Main definitions and results

* `New.classSum_card_norm_one_eq_mass`: let `E` be stably unramified (`New.HasPrimitiveRoot5040`:
  `E` contains a primitive root of unity of order `5040`, so it is unramified over its maximal real
  subfield at all finite places). Then the class sum in rank `j + 1` of the number of lattice
  vectors of norm `1` is the mass in rank `j`.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index of a ring R.
* `New.lintegral_le_idealZeta_mul`: let ζ_R(μ) ≤ 2. An integral is at most ζ_R(μ)·V if almost every
  point x of the domain lies in some set S(I), for an ideal I of finite index, with
  [R : I]^μ · f(x) · (measure of S(I)) ≤ V, for the integrand f.
* `New.lintegral_gauss_sum_le_idealZeta`: if ζ_Ô(μ) ≤ 2 and 2(μ + 1) ≤ n, the integral over b of
  |∫_{Ô^n} ψ_f(b(w*w − Γ)/2) dw| is at most ζ_Ô(μ)·vol(Ô^n).

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.

## Relation to the literature

Part of a known result, the mass formula for unimodular hermitian lattices: masses in consecutive
ranks are compared through the class sums of norm one vectors. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.

Part of a known result, Siegel's formula for representing a number by a hermitian form, with
bounds on the local densities: the Gauss sums are bounded at all finite places at once, by sorting
the characters by their conductor ideal. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

/-!
## Positivity of masses and class sums of norm one vectors

Both class sums are computed by `New.classSum_card_orbit`, the second with Witt's theorem.
-/

section MassBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.U _root_.Fintype _root_.GRHReadable.Function _root_.Function

namespace New

variable {E : Type*} [Field E] [CMType E] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An element `g` of the finite adelic unitary group lies in `stdRatPoints`, the image of the
unitary group over `E`, if and only if all its matrix entries come from `E`. -/
lemma mem_stdRatPoints_iff {g : Gf E κ} :
    g ∈ (stdRatPoints : Subgroup (Gf E κ)) ↔
      ∀ i j : κ, g.val i j ∈ (algebraMap E (𝔸f E)).range := by
  refine ⟨?_, fun h_entries ↦ ?_⟩
  · rintro ⟨γ, rfl⟩ i j
    simp [stdSpace_embFin]
  · -- The matrix `M` of rational preimages of the entries is unitary, as its image `g` is.
    choose M hM using h_entries
    obtain ⟨γ, -, hγ⟩ := mem_range_map (J := 1) (g := g) (by simp)
      (algebraMap E (𝔸f E)).injective isUnit_one (by simp) (M := .of M) (ext hM)
    exact ⟨γ, (Subtype.ext (stdSpace_embFin γ)).trans hγ⟩

variable (E κ)

variable {E κ}
/-- The vectors of norm `1` in the lattice of `g`: the `y` in `E^κ` with `star y ⬝ᵥ y = 1` that
`g⁻¹` maps into the integral lattice `Ô^κ`, for a finite adelic unitary matrix `g`. -/
def normOneLatticeVectors (g : Gf E κ) : Set (κ → E) :=
  {y : κ → E | star y ⬝ᵥ y = 1 ∧ ∀ i : κ, (g⁻¹.val.val *ᵥ algebraMap E (𝔸f E) ∘ y) i ∈ Ô E}

/-- A vector of norm `1` is a column with Gram matrix `1` for the standard form. -/
lemma replicateCol_gram_eq_one {R : Type*} [CommRing R] [StarRing R] {x : κ → R}
    (hx : star x ⬝ᵥ x = 1) :
    (replicateCol Unit x)ᴴ * (1 : Matrix κ κ R) * replicateCol Unit x = 1 := by
  simpa [← ext_iff, mul_apply, dotProduct] using hx

/-- Witt's theorem for vectors: the unitary group over `E` moves any vector of norm `1` to any
other. -/
lemma exists_mulVec_eq_of_star_dotProduct_eq_one {x y : κ → E} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : ∃ γ : U (1 : Matrix κ κ E), γ.val.val *ᵥ x = y := by
  obtain ⟨γ, hγ⟩ := witt exists_isUnit_sub_star (by simp) isUnit_one
    ⟨_, replicateCol_gram_eq_one hx⟩ ⟨_, replicateCol_gram_eq_one hy⟩
    ((replicateCol_gram_eq_one hx).trans (replicateCol_gram_eq_one hy).symm)
  exact ⟨γ, congrFun (congrArg transpose hγ) ()⟩

/-- Witt's theorem for integral vectors, with `E` stably unramified: the stabiliser `stdLevel E κ`
of the standard lattice moves any integral vector of norm `1` to any other. -/
lemma exists_mem_stdLevel_mulVec_eq_of_norm_one [HasPrimitiveRoot5040 E] {x y : κ → 𝔸f E}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hx_int : ∀ i : κ, x i ∈ Ô E)
    (hy_int : ∀ i : κ, y i ∈ Ô E) : ∃ k ∈ stdLevel E κ, k.val.val *ᵥ x = y := by
  obtain ⟨k, hk, hkxy⟩ := witt_Ô_of_orthonormal (replicateCol_gram_eq_one hx)
    (replicateCol_gram_eq_one hy) (fun i _ ↦ hx_int i) fun i _ ↦ hy_int i
  exact ⟨k, hk, congrFun (congrArg transpose hkxy) ()⟩

variable (E)

open _root_.MulAction _root_.Pointwise in
/-- Let `e` be the last basis vector of `E^(j+1)` and `g` a finite adelic unitary matrix, with `E`
containing a primitive root of unity of order `5040` (`HasPrimitiveRoot5040`). The vectors of norm
`1` in the lattice of `g` (`normOneLatticeVectors`) have as image in the adelic vectors
`Γ e ∩ g K₀ e`, for the rational points `Γ` and the stabiliser `K₀` of the standard lattice. -/
lemma image_normOneLatticeVectors_eq_orbit_inter [HasPrimitiveRoot5040 E] {j : ℕ}
    (g : Gf E (Fin j ⊕ Unit)) :
    (fun y : Fin j ⊕ Unit → E ↦ algebraMap E (𝔸f E) ∘ y) '' normOneLatticeVectors g =
      orbit (stdRatPoints : Subgroup (Gf E (Fin j ⊕ Unit)))
          (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) ∩
        g • orbit (stdLevel E (Fin j ⊕ Unit)) (Pi.single (.inr ()) 1 : Fin j ⊕ Unit → 𝔸f E) := by
  let e {R : Type _} [CommRing R] : Fin j ⊕ Unit → R := Pi.single (.inr ()) 1
  have norm_col {R : Type _} [CommRing R] [StarRing R] (u : U (1 : Matrix (Fin j ⊕ Unit) _ R)) :
      star (u.val.val *ᵥ e) ⬝ᵥ u.val.val *ᵥ e = 1 := by simpa [e] using U.form_mulVec_mulVec u e e
  let emb : U (stdSpace E (Fin j ⊕ Unit)).J →* Gf E _ := (stdSpace E (Fin j ⊕ Unit)).embFin
  have embFin_smul (γ : U (stdSpace E (Fin j ⊕ Unit)).J) :
      emb γ • e = algebraMap E (𝔸f E) ∘ (γ.val.val *ᵥ e) :=
    show _ *ᵥ e = _ by simp [funext_iff, e, emb]
  ext y
  rw [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · -- Witt's theorem over `E` moves `e` to `y`, and over `Ô E` it moves `e` to `g⁻¹ • y`.
    rintro ⟨y, ⟨h_norm, h_int⟩, rfl⟩
    obtain ⟨γ, rfl⟩ := exists_mulVec_eq_of_star_dotProduct_eq_one (x := e) (by simp [e]) h_norm
    -- `g⁻¹ y` is the image of `e` under a unitary matrix, so it has norm `1`.
    have h_norm' : star ((g⁻¹ * emb γ) • e) ⬝ᵥ (g⁻¹ * emb γ) • e = (1 : 𝔸f E) := norm_col _
    rw [mul_smul, embFin_smul γ] at h_norm'
    obtain ⟨k, hk, hke⟩ := exists_mem_stdLevel_mulVec_eq_of_norm_one (x := e) (by simp [e]) h_norm'
      (by simp [e, Pi.single_apply, apply_ite]) h_int
    exact ⟨⟨⟨_, γ, rfl⟩, embFin_smul γ⟩, ⟨k, hk⟩, hke⟩
  · -- Conversely `y` is the last column of `γ`, so of norm `1`, and `g⁻¹ • y` is the last
    -- column of `k`, so integral.
    rintro ⟨⟨⟨_, γ, rfl⟩, hγ⟩, ⟨k, hk_mem⟩, hk : k.val.val *ᵥ e = g⁻¹.val.val *ᵥ y⟩
    obtain rfl : algebraMap E (𝔸f E) ∘ (γ.val.val *ᵥ e) = y := (embFin_smul γ).symm.trans hγ
    refine ⟨γ.val.val *ᵥ e, ⟨norm_col γ, fun i ↦ ?_⟩, rfl⟩
    rw [← hk]
    simpa [e] using mem_stdLevel.1 hk_mem i (.inr ())

end New

end MassBasic

/-!
## Ideal zeta functions and integrals of adelic Gauss sums

`New.Ô` is the ring of integral finite adeles, `New.stdLattice` the lattice Ô^n, `New.ψf` the
standard additive character, and `New.volÔ` the volume of Ô.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.GRHReadable.Set _root_.Set _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.stdLattice

variable {A n : Type} [CommRing A] {R : Subring A} {μ e : ℕ} {E : Type _} [Field E] [NumberField E]

/-- The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a natural
number s, with values in [0, ∞]. -/
noncomputable def idealZeta (R : Subring A) (s : ℕ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- A number whose positive power is at most `1 + 2⁻¹ ^ e` is at most `2`. -/
lemma le_two_of_pow_le_ofReal {x : ℝ≥0∞}
    (h_pow : x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ e)) : x ≤ 2 := by
  rw [← ENNReal.pow_le_pow_left_iff μ.succ_ne_zero]
  calc x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 1) := by grw [h_pow, pow_le_one₀ (by simp) (by norm_num)]
    _ ≤ 2 ^ (μ + 1) := by simpa [one_add_one_eq_two] using le_self_pow₀ one_le_two μ.succ_ne_zero

/-- Summation over ideals: let `idealZeta R μ ≤ 2`. If almost every `x` in `s` lies in a set
`S I`, `I` an ideal of finite index, with `[R : I] ^ μ * f x * ρ (S I) ≤ V`, then the integral of
`f` over `s` is at most `idealZeta R μ * V`. -/
lemma lintegral_le_idealZeta_mul (hμ : idealZeta R μ ≤ 2) {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {f : α → ℝ≥0∞} {V : ℝ≥0∞} {s : Set α} (S : Ideal R → Set α)
    (h_cover : ∀ᵐ x : α ∂ρ, x ∈ s → ∃ I : Ideal R,
      I.cardQuot ≠ 0 ∧ x ∈ S I ∧ I.cardQuot ^ μ * (f x * ρ (S I)) ≤ V) :
    ∫⁻ x : α in s, f x ∂ρ ≤ idealZeta R μ * V := by
  -- A series of nonzero terms with finite sum has countably many terms.
  have countable : Countable {I : Ideal R // I.cardQuot ≠ 0} := countable_univ_iff.1
    ((Summable.countable_support_ennreal (hμ.trans_lt ofNat_lt_top).ne).mono fun I _ ↦ by simp)
  -- `T I` is the part of `S I` on which the bound holds; these sets cover almost all of `s`.
  let T (I : {I : Ideal R // I.cardQuot ≠ 0}) : Set α :=
    {x : α | x ∈ S I ∧ I.val.cardQuot ^ μ * (f x * ρ (S I)) ≤ V}
  have cover : ∀ᵐ x : α ∂ρ, x ∈ s → x ∈ ⋃ I, T I := by simpa [T, and_left_comm] using h_cover
  have piece (I : {I : Ideal R // I.cardQuot ≠ 0}) :
      ∫⁻ x : α in T I, f x ∂ρ ≤ (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ μ * V := by
    have sup_bound : ∫⁻ x : α in T I, f x ∂ρ ≤ (⨆ x ∈ T I, f x) * ρ (S I) := by
      grw [setLIntegral_mono measurable_const fun _ ↦ le_biSup f, setLIntegral_const,
        measure_mono fun _ hx ↦ hx.1]
    grw [sup_bound]
    simp_rw [ENNReal.iSup_mul, iSup_le_iff, ← ENNReal.inv_pow]
    exact fun x hx ↦ (ENNReal.mul_le_iff_le_inv (by simp [I.2]) (by simp)).1 hx.2
  refine (lintegral_mono_set' cover).trans ((lintegral_iUnion_le T f).trans ?_)
  grw [piece, ENNReal.tsum_mul_right, idealZeta]

lemma coe_stdLattice :
    (stdLattice E n : Set (n → 𝔸f E)) = univ.pi fun _ : n ↦ (Ô E : Set (𝔸f E)) :=
  Set.ext fun _ ↦ Set.mem_univ_pi.symm

section GaussSums

variable {E : Type _} [Field E] [CMType E]

/-- The group of finite adeles `r` such that the character `v ↦ ψ_f(b r v)` of `Ô` is trivial. -/
noncomputable def characterKernel {E : Type*} [Field E] [NumberField E] (b : 𝔸f E) :
    AddSubgroup (𝔸f E) where
  carrier := {r : 𝔸f E | ∀ v : Ô E, ψf E (b * r * v) = 1}
  zero_mem' := by simp
  add_mem' := by simp +contextual [mul_add, add_mul, map_add_eq_mul]
  neg_mem' := by simp +contextual [map_neg_eq_inv]

/-- The group `characterKernel b` of the `r` for which `v ↦ ψ_f(b r v)` is trivial on `Ô` is open:
it contains the preimage of `Ô` under multiplication by `b`. -/
lemma isOpen_characterKernel (b : 𝔸f E) : IsOpen (characterKernel b : Set (𝔸f E)) :=
  (characterKernel b).isOpen_of_mem_nhds (g := 0) <| Filter.mem_of_superset
    ((isOpen_Ô.preimage (continuous_const_mul b)).mem_nhds (by simp))
    fun _ hr v ↦ ψf_eq_one_of_mem (mul_mem hr v.2)

/-- The largest ideal of `Ô` on which the character `v ↦ ψ_f(b v)` is trivial. -/
noncomputable def conductorIdeal {E : Type*} [Field E] [NumberField E] (b : 𝔸f E) :
    Ideal (Ô E) where
  toAddSubmonoid := ((characterKernel b).addSubgroupOf (Ô E).toAddSubgroup).toAddSubmonoid
  smul_mem' c r hr v := by simpa [mul_assoc, mul_left_comm] using hr (c * v)

/-- The conductor ideal of a finite adele `b`, the largest ideal of `Ô` on which `v ↦ ψ_f(b v)` is
trivial, has finite index. -/
lemma cardQuot_conductorIdeal_ne_zero (b : 𝔸f E) : (conductorIdeal b).cardQuot ≠ 0 :=
  isCompact_Ô.relIndex_ne_zero_add (isOpen_characterKernel b)

/-- Let `E` be a CM field. Take a self-adjoint finite adele `b`, a finite adele `Γ`, and
`I = conductorIdeal b`, the largest ideal of `Ô` on which `v ↦ ψ_f(b v)` is trivial. Then the Gauss
sum `G = ∫_{Ô^n} ψ_f(b (w* w - Γ) / 2) dw` satisfies
`[Ô : I] ^ card n * |G| ^ 2 ≤ (volÔ ^ card n) ^ 2`, where `ψ_f` is the standard additive character
of the finite adeles and `volÔ = 2^{r₂}/√|disc E|`. -/
lemma gauss_sum_sq_le [Fintype n] (b : selfAdjoint (𝔸f E)) (Γ : 𝔸f E) :
    (conductorIdeal b.val).cardQuot ^ card n *
        ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
          (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ^ 2 ≤
      (volÔ E ^ card n) ^ 2 := by
  classical
  let K : AddSubgroup (𝔸f E) := characterKernel b.1
  have K_open : IsOpen (K : Set (𝔸f E)) := isOpen_characterKernel b.1
  -- Weyl differencing: the squared modulus of `∫ F` is the integral of the autocorrelation `corr`.
  let L : Set (n → 𝔸f E) := ↑(stdLattice E n)
  let F (w : n → 𝔸f E) : ℂ := ψf E ((2⁻¹ : E) * (b.1 * (star w ⬝ᵥ w - Γ)))
  have F_cont : Continuous F := continuous_ψf.subtype_val.comp (by fun_prop)
  let corr (d : n → 𝔸f E) : ℂ := ∫ w in L, starRingEnd ℂ (F w) * F (w + d)
  -- Translating `w` by `star v` in the entry `i` multiplies `corr d` by `ψf E (b * d i * v)`
  -- and keeps `L`; so `corr d = 0` unless all `d i` are in `K`.
  let Kn : Set (n → 𝔸f E) := univ.pi fun _ : n ↦ (K : Set (𝔸f E))
  have corr_eq_zero (d : n → 𝔸f E) (hdK : d ∉ Kn) : corr d = 0 := by
    by_contra h_ne
    refine hdK fun i _ v ↦ ?_
    suffices (ψf E (b * d i * v) : ℂ) * corr d = corr d from
      Circle.ext ((mul_eq_right₀ h_ne).1 this)
    let t : n → 𝔸f E := star (v : 𝔸f E) • Pi.single i 1
    have integrand_eq (w : n → 𝔸f E) :
        (ψf E (b * d i * v) : ℂ) * (starRingEnd ℂ (F w) * F (w + d)) =
          starRingEnd ℂ (F (t + w)) * F (t + w + d) := by
      rw [← ψf_inv_two_mul_add_star]
      simp [t, F, ← coe_inv_eq_conj, ← Circle.coe_mul, ← map_neg_eq_inv, ← map_add_eq_mul]
      ring_nf
    simp only [corr, ← integral_const_mul, integrand_eq]
    exact setIntegral_add_left_eq_self_of_mem (fun w ↦ starRingEnd ℂ (F w) * F (w + d))
      (smul_mem_stdLattice (star_mem_Ô v.2) (single_mem_intVectors i))
  have sq_eq : starRingEnd ℂ (∫ w in L, F w) * ∫ w in L, F w = ∫ d in L, corr d := by
    -- Fubini, and translation by `w ∈ L` in the inner integral
    rw [← integral_conj, ← integral_mul_const, ← integral_integral_swap]
    · exact setIntegral_congr_fun isOpen_stdLattice.measurableSet fun w hw ↦ by
        rw [integral_const_mul, setIntegral_add_left_eq_self_of_mem F hw]
    · rw [prod_restrict]
      exact (isCompact_stdLattice.prod isCompact_stdLattice).integrableOn _
  have vol_K : (conductorIdeal b.1).cardQuot * volume (K ∩ Ô E : Set (𝔸f E)) = volÔ E :=
    (relIndex_add_measure_inf (K := (Ô E).toAddSubgroup) isCompact_Ô K_open _).trans volume_Ô
  -- As `‖F‖ = 1` and `corr` vanishes off `K ^ n`, the square is at most a product of volumes.
  have h_sq : ‖∫ w in L, F w‖ₑ ^ 2 ≤ (volume (K ∩ Ô E : Set (𝔸f E)) * volÔ E) ^ card n := calc
      _ = ‖∫ d in Kn, corr d ∂volume.restrict L‖ₑ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero corr_eq_zero, ← sq_eq, enorm_mul,
          RCLike.enorm_conj, sq]
      _ ≤ ∫⁻ d in Kn, (∫⁻ w in L, ‖starRingEnd ℂ (F w) * F (w + d)‖ₑ) ∂volume.restrict L :=
        (enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun _ ↦ enorm_integral_le_lintegral_enorm _)
      _ = volume (Kn ∩ L) * volume L := by
        simp [Kn, F, ← ofReal_norm, Circle.norm_coe, MeasurableSet.univ_pi, K_open.measurableSet,
          mul_comm]
      _ = _ := by simp [Kn, L, coe_stdLattice, ← pi_inter_distrib, volume_pi_pi, mul_pow]
  grw [h_sq, ← mul_pow, ← mul_assoc, vol_K, ← sq, pow_right_comm]

/-- Let `E` be a CM field, and let `ζ_Ô(μ) = idealZeta (Ô E) μ = Σ_I [Ô : I]^(−μ)`, summed over the
ideals `I` of finite index in `Ô`. If `ζ_Ô(μ) ≤ 2` and the rank `card n` is at least `2 (μ + 1)`,
then for every finite adele `Γ` the lower integral over the self-adjoint finite adeles `b` (for the
volume under which each coset of `selfAdjointCodifferent E 1` has measure one) of
`|∫_{Ô^n} ψ_f(b (w* w - Γ) / 2) dw|` is at most `ζ_Ô(μ) · volÔ ^ card n`. Here `ψ_f` is the standard
additive character and `volÔ = 2^{r₂}/√|disc E|`. This is the convergence bound for the finite part
of the singular series. -/
lemma lintegral_gauss_sum_le_idealZeta (hμ : idealZeta (Ô E) μ ≤ 2) [Fintype n]
    (hd : 2 * (μ + 1) ≤ card n) (Γ : 𝔸f E) :
    ∫⁻ b : selfAdjoint (𝔸f E), ‖∫ w : n → 𝔸f E in (stdLattice E n : Set (n → 𝔸f E)),
        (ψf E ((2⁻¹ : E) * (b.val * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ≤
      idealZeta (Ô E) μ * volÔ E ^ card n := by
  -- Sort the `b` by their conductor ideal `I`. The `b` with a given `I` of index `y` lie in at most
  -- `y` cosets of `selfAdjointCodifferent E 1`, one for each character of `Ô ⧸ I`.
  let ξ (a : selfAdjoint (𝔸f E)) (v : Ô E) : ℂ := ψf E (a.1 * v)
  -- `S I` has, for each character `χ` of `Ô ⧸ I`, a coset that holds all `b` with `ξ b = χ`.
  let S (I : Ideal (Ô E)) : Set (selfAdjoint (𝔸f E)) := ⋃ χ : AddChar (Ô E ⧸ I.toAddSubgroup) ℂ,
    (fun b ↦ -Function.invFun ξ (fun v ↦ χ v) + b) ⁻¹' selfAdjointCodifferent E 1
  refine (setLIntegral_univ _).ge.trans (lintegral_le_idealZeta_mul hμ S (.of_forall fun b _ ↦ ?_))
  let I : Ideal (Ô E) := conductorIdeal b.1
  have index_ne : I.cardQuot ≠ 0 := cardQuot_conductorIdeal_ne_zero b.1
  have : Fintype (Ô E ⧸ I.toAddSubgroup) := fintypeOfIndexNeZero index_ne
  have mem_S : b ∈ S I := by
    -- `ξ b` is trivial on `I`, so it descends to a character of `Ô ⧸ I`
    let ξb : Ô E →+ Additive ℂ := (coeHom.compAddChar (ψf E)).toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft b.1).comp (Ô E).subtype.toAddMonoidHom)
    have h_trivial (r : Ô E) (hr : r ∈ I.toAddSubgroup) : ξb r = 0 := by
      simp [ξb, show ψf E (b.1 * r) = 1 by simpa using hr 1]

    let χ : AddChar (Ô E ⧸ I.toAddSubgroup) ℂ :=
      toAddMonoidHomEquiv.symm (QuotientAddGroup.lift I.toAddSubgroup ξb h_trivial)
    -- The chosen representative `a` of that character differs from `b` by the codifferent.
    let a : selfAdjoint (𝔸f E) := Function.invFun ξ (ξ b)
    have h_eq (x : Ô E) : ψf E (a.1 * x) = ψf E (b.1 * x) :=
      Circle.ext (congrFun (Function.invFun_eq ⟨b, rfl⟩ : ξ a = ξ b) x)
    have h_codiff : -a + b ∈ selfAdjointCodifferent E 1 := fun x hx ↦ by
      simp [add_mul, map_add_eq_mul, map_neg_eq_inv, h_eq ⟨x, hx⟩]
    exact mem_iUnion.2 ⟨χ, h_codiff⟩
  have measure_S : volume (S I) ≤ I.cardQuot := by
    -- there are as many characters of `Ô ⧸ I` as elements, and each coset has mass one
    grw [measure_iUnion_le]
    simp [show card (Ô E ⧸ I.toAddSubgroup) = I.cardQuot from card_eq_nat_card]
  -- As `2 * (μ + 1) ≤ card n`, the Gauss sum saves `[Ô : I] ^ (μ + 1)`; one factor `[Ô : I]` pays
  -- for the cosets.
  set gauss : ℝ≥0∞ := ‖∫ w in (stdLattice E n : Set (n → 𝔸f E)),
    (ψf E ((2⁻¹ : E) * (b.1 * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ
  have gauss_le : I.cardQuot ^ (μ + 1) * gauss ≤ volÔ E ^ card n := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← pow_mul']
    calc
      _ ≤ I.cardQuot ^ card n * gauss ^ 2 := by
        gcongr
        simp [index_ne.pos.nat_succ_le]
      _ ≤ (volÔ E ^ card n) ^ 2 := gauss_sum_sq_le b Γ
  refine ⟨I, index_ne, mem_S, ?_⟩
  grw [measure_S, ← gauss_le, pow_succ, mul_comm gauss, mul_assoc]

end GaussSums

open _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Real _root_.Complex

/-- For a number field `E` and natural numbers `u, v, n` with `n · [E : ℚ] ≤ 2^v`, the `n`-th power
of the ideal zeta sum `idealZeta (Ô E) (u + v + 4) = Σ_I [Ô : I]^(−(u+v+4))` is at most
`1 + 2^(−u)`. The sum runs over the ideals `I` of finite index in the integral finite adeles `Ô` of
`E`. -/
lemma idealZeta_intAdeles_pow_le (u : ℕ) {v n : ℕ} (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by
  -- Contraction to `𝓞 E` is injective on ideals of finite index and keeps the index, so `idealZeta`
  -- is at most the Dedekind zeta value, an Euler product whose logarithm is small.
  have index_mem (I : Ideal (Ô E)) : ↑I.cardQuot ∈ I.under (𝓞 E) := by
    simpa [Ideal.mem_comap, Submodule.cardQuot] using nsmul_index_mem I.toAddSubgroup 1
  set σ : ℕ := u + v + 4
  let term (J : Ideal (𝓞 E)) : ℝ := (J.absNorm : ℝ)⁻¹ ^ σ
  let P : ℂ := eulerProd (K := E) (fun _ ↦ 1) σ
  have euler : HasSum term P.re :=
    (hasSum_re (hasSum_eulerProd (s := σ) 1 (by simp) (mod_cast by lia))).congr_fun fun J ↦
      (ofReal_re (term J)).symm.trans (by simp [term, cpow_neg])
  let contract (I : {I : Ideal (Ô E) // I.cardQuot ≠ 0}) : Ideal (𝓞 E) := I.val.under (𝓞 E)
  have inj : contract.Injective :=
    (LeftInvOn.injOn fun I hI ↦ map_under_Ô (by simpa) (index_mem I)).injective
  have same_index (I) : absNorm (contract I) = I.val.cardQuot :=
    card_eq_of_bijective _ (bijective_quot_Ô (by aesop) rfl (index_mem I))
  have zeta_le_euler : idealZeta (Ô E) σ ≤ ENNReal.ofReal P.re := calc
      _ = ∑' I, ENNReal.ofReal (term (contract I)) := tsum_congr fun I ↦ by
        simp [term, same_index, ofReal_inv_of_pos, I.2.pos, ENNReal.inv_pow]
      _ ≤ ∑' J, ENNReal.ofReal (term J) :=
        tsum_comp_le_tsum_of_injective inj fun J ↦ ENNReal.ofReal (term J)
      _ = _ := by rw [← ofReal_tsum_of_nonneg (by simp [term]) euler.summable, euler.tsum_eq]
  have log_le : ‖P‖.log ≤ 2 * Module.finrank ℚ E * 2 ^ (2 - σ : ℝ) :=
    le_of_abs_le (eulerProd_ne_zero_and_abs_log_norm_le (by simp) (by grind) le_rfl).2
  -- With `x = 2⁻¹ ^ u`: `n` times the bound is at most `2 x / (x + 2) ≤ log (1 + x)`.
  have exponent_le : n * (2 * Module.finrank ℚ E * 2 ^ (2 - σ : ℝ)) ≤ (1 + 2⁻¹ ^ u : ℝ).log := by
    have cleared : n * 2 ^ 2 * Module.finrank ℚ E * (1 + 2 * 2 ^ u) ≤ 2 ^ σ := by
      grw [mul_right_comm n, h_le, u.one_le_two_pow]
      lia
    -- The bound `n · 2 [E : ℚ] · 2 ^ (2 - σ) ≤ 2 x / (x + 2)` is `cleared` without denominators.
    grw [← le_log_one_add_of_nonneg (by positivity)]
    simpa [Real.rpow_sub, field] using mod_cast cleared
  calc
    idealZeta (Ô E) σ ^ n ≤ ENNReal.ofReal ‖P‖ ^ n := by grw [zeta_le_euler, re_le_norm]
    _ ≤ ENNReal.ofReal (Real.exp (n * (2 * Module.finrank ℚ E * 2 ^ (2 - σ : ℝ)))) := by
      grw [le_exp_log ‖P‖, log_le, ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
    _ ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by grw [exponent_le, Real.exp_log (by positivity)]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

section LocalComponents

open _root_.RestrictedProduct

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))

open scoped _root_.Classical in
lemma adeleOfLocal_apply (y : LocProd P) (w : FinPlace E) :
    adeleOfLocal P y w = if h : w ∈ P then y ⟨w, h⟩ else 0 :=
  rfl

/-- Projecting to the places in `P` and extending by zero is multiplication by `idem P`, the adele
with component `1` on `P` and `0` elsewhere. -/
lemma adeleOfLocal_evalPlaces (x : 𝔸f E) : adeleOfLocal P (evalPlaces P x) = idem P * x := by
  ext w
  by_cases hw : w ∈ P <;> simp [adeleOfLocal_apply, hw]

end LocalComponents

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-- Haar measure of `V_l`, as a measure on all vectors: the image of the volume on the coordinates
of floor at least `l` under extension by zero. -/
abbrev FloorGroups.floorVolume (l : ℕ) : Measure (𝔰.BesselIndex → A) :=
  Measure.map (fun v ↦ inclMatrix A (Subtype.val : {i // l ≤ floorOf i} → 𝔰.BesselIndex) *ᵥ v)
    volume

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m}
  (b : Fin 𝔰.n)
  [MeasurableSpace Z]
  {ζ : Measure Z}

/-- Reindexing the coordinates along a bijection preserves the volume. -/
lemma measurePreserving_inclMatrix (g : n ≃ k) : MeasurePreserving (inclMatrix A g *ᵥ ·) := by
  have h_eq : (inclMatrix A g *ᵥ ·) =
      (MeasurableEquiv.piCongrLeft (fun _ : n ↦ A) g.symm).symm := by
    ext v i
    simp [inclMatrix, submatrix_mulVec_equiv, MeasurableEquiv.piCongrLeft]
  rw [h_eq]
  exact (measurePreserving_piCongrLeft _ g.symm).symm

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- The Gram matrix of the standard basis vectors `e_(g j)` for `J` is the submatrix of `J` on the
indices `g j`. -/
lemma gram_inclMatrix {n : Type*} (g : n → k) (J : Matrix k k A) :
    (inclMatrix A g)ᴴ * J * inclMatrix A g = J.submatrix g g := by
  simp [inclMatrix, mul_apply, ← ext_iff, Matrix.one_apply]

/-- If `f` enumerates the basis indices of `V_l` without repetition, then extension by zero along
`f` carries the volume of `n → A` to the Haar measure of `V_l`. -/
lemma map_inclMatrix_eq_floorVolume (f : n → 𝔰.BesselIndex)
    (hf_inj : Injective f := by intro; simp)
    (hf_range : ∀ i : 𝔰.BesselIndex, i ∈ Set.range f ↔ l ≤ floorOf i := by simp) :
    volume.map (inclMatrix A f *ᵥ ·) = floorVolume l := by
  -- `f` factors through a bijection `e` onto the indices of `V_l`, which permutes the coordinates
  let e : n ≃ {i : 𝔰.BesselIndex // l ≤ floorOf i} :=
    (Equiv.ofInjective f hf_inj).trans (.subtypeEquivRight hf_range)
  have h_incl : inclMatrix A (Subtype.val : {i : 𝔰.BesselIndex // l ≤ floorOf i} → 𝔰.BesselIndex) *
      inclMatrix A e = inclMatrix A f := mul_inclMatrix ..
  rw [floorVolume, ← (measurePreserving_inclMatrix e).map_eq]
  simp (disch := fun_prop) [Measure.map_map, comp_def, h_incl]

/-- Extension by zero from the middle block carries the volume to the Haar measure of `V_ϱ`. -/
lemma map_inclMatrix_middle_eq_floorVolume :
    volume.map (inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·) =
      floorVolume 𝔰.top :=
  map_inclMatrix_eq_floorVolume _ (inr_injective.comp inl_injective) (by simp)

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- The group `G_l` is a measurable set: finitely many entries are prescribed. -/
lemma measurableSet_floorGroup : MeasurableSet (T.floorGroup l : Set T.G) :=
  (isClosed_of_entries_eq_one mem_floorGroup).measurableSet

variable [H : IsHermitianUnit T.splitGram] in
instance instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure : SFinite (heisenbergMeasure l : Measure T.G) := by
  fun_cases heisenbergMeasure <;> infer_instance

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

/-- For measures σ_l on the unitary group, the convolution σ_0 ∗ ⋯ ∗ σ_{j−1} in ascending order; the
Dirac measure at 1 if j = 0. -/
def ascConv : ℕ → Measure T.G
  | 0 => dirac 1
  | j + 1 => ascConv j ∗ₘ σ j

instance instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv : SFinite (ascConv σ j) := by fun_induction ascConv <;> infer_instance

variable {σ}

omit [SFinite μ] in
/-- The convolution of two measures carried by a measurable subgroup `S` is carried by `S`. -/
lemma ae_mem_mconv (hμ : ∀ᵐ x : T.G ∂μ, x ∈ S) (hν : ∀ᵐ x : T.G ∂ν, x ∈ S)
    (hS : MeasurableSet (S : Set T.G) := by exact measurableSet_floorGroup) :
    ∀ᵐ x : T.G ∂μ ∗ₘ ν, x ∈ S :=
  (ae_map_iff (by fun_prop) hS).2
    (.mono (measure_prod_compl_eq_zero hμ hν) fun _ hx ↦ S.mul_mem hx.1 hx.2)

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.skewCoords_I_smul_hermOfReal _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace New.Shape

variable (𝔰 : Shape)

/-! ### The group -/

/-! ### The form, the column matrices of the basis vectors, parameters of unipotents -/

/-- The matrix whose ϱ+1 columns are the basis vectors of the frame (e_0, …, e_{ϱ-1}, z). -/
abbrev frameCols : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ := inclMatrix ℂ 𝔰.besselFrame

end New.Shape namespace New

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

attribute [local simp] _root_.GRHReadable.New.RealPlace.val_unipotentOf_coe in
/-- Let s be in `G₁`, let h be the form `J₁`, and let the ϱ columns B_b of B span an isotropic space
and be dual to the frame (`frameCols`) moved by s: h(s e_a, B_b) = δ_ab and h(s z, B_b) = 0, which
are the entries of `inclMatrix ℂ castSucc`. Then B = s u (e*_0, …, e*_{ϱ-1}) for some
u = `New.RealPlace.unipotentOf` q in the frame-fixing unipotent group 𝖴⁰. -/
theorem exists_mul_unipotentOf_dualCols_eq {s : 𝔰.G₁} {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ}
    (h_dual : (s.val.val * 𝔰.frameCols)ᴴ * 𝔰.J₁ * B = inclMatrix ℂ castSucc)
    (h_isotropic : Bᴴ * 𝔰.J₁ * B = 0) :
    ∃ q : 𝔰.UnipotentParams, (s * unipotentOf q).val.val * 𝔰.dualCols = B := by
  -- Translate by `s⁻¹`; the coordinates `q` are read off the rows of `C` at the `x_i` and the
  -- skew-hermitian part of the rows at the `e_a`.
  obtain ⟨C, rfl⟩ : ∃ C, B = s.val.val * C := ⟨s⁻¹.val.val * B, by simp⟩
  rw [U.gram_invariant] at h_dual h_isotropic
  let q : 𝔰.UnipotentParams := (-Cᴴ * 𝔰.definiteCols, skewCoords (skewAdjointPart ℝ C.toRows₁))
  suffices h_cols : (unipotentOf q).val.val * 𝔰.dualCols = C from
    ⟨q, by simp [-val_unipotentOf_coe, Matrix.mul_assoc, h_cols]⟩
  -- As duality fixes the rows at `e*_a` and `z`, isotropy says that the hermitian part of the rows
  -- at the `e_a` is `-q.1 * q.1ᴴ / 2`.
  have h_block (a b : Fin 𝔰.ϱ) : star (C (Sum.inl b) a) + C (Sum.inl a) b +
      ∑ k : 𝔰.κ, star (C (𝔰.indexX₀ k) a) * C (𝔰.indexX₀ k) b = 0 := by
    simp_all [inclMatrix, J₁_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, forall_fin_succ', ne_of_gt]
  have h_top (a b : Fin 𝔰.ϱ) : 2⁻¹ * (C (Sum.inl a) b - star (C (Sum.inl b) a)) -
      2⁻¹ * ∑ k : 𝔰.κ, star (C (𝔰.indexX₀ k) a) * C (𝔰.indexX₀ k) b = C (Sum.inl a) b := by
    linear_combination (-2⁻¹ : ℂ) * h_block a b
  -- Duality fixes the rows at `e*_a` and `z`; `h_top` is the remaining block, at the `e_a`.
  simp_all [q, -map_sub, inclMatrix, J₁_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_assoc, ← ext_iff, Matrix.mul_apply, Matrix.one_apply,
    forall_fin_succ', Fin.ne_of_gt, sub_eq_zero]

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatricesNearIdentity
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

lemma frobenius_norm_sq_eq_sum : ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 := by
  simp only [frobenius_norm_def, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- The Cauchy–Schwarz inequality for the trace form: `‖tr (X * Y)‖` is at most the product of the
Hilbert–Schmidt norms of `X` and `Y`. -/
lemma norm_trace_mul_le_norm_mul_norm (X Y : Matrix n n ℂ) : ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  -- The trace is the inner product of `Xᴴ` and `Y` as vectors of entries.
  let vec (M : Matrix n n ℂ) : PiLp 2 fun _ : n ↦ EuclideanSpace ℂ n :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (M i)
  have h_vec (M : Matrix n n ℂ) : ‖vec M‖ = ‖M‖ := rfl
  calc ‖(X * Y).trace‖ = ‖inner ℂ (vec (star X)) (vec Y)‖ := by
        rw [trace_mul_comm]
        simp [vec, inner, trace, mul_apply]
    _ ≤ ‖X‖ * ‖Y‖ := by grw [norm_inner_le_norm, h_vec, h_vec, norm_star]

lemma norm_trace_mul_le {X Y : Matrix n n ℂ} {ρ σ : ℝ} (hX : ‖X‖ ≤ ρ) (hY : ‖Y‖ ≤ σ) :
    ‖(X * Y).trace‖ ≤ ρ * σ := by
  grw [norm_trace_mul_le_norm_mul_norm, hX, hY]
  exact (norm_nonneg X).trans hX

lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  simp [trace, mul_apply, conj_mul']

/-- Left multiplication by a unitary matrix preserves the Hilbert–Schmidt norm. -/
lemma frobenius_norm_mul_of_unitary (hX : Xᴴ * X = 1) (Y : Matrix n n ℂ) : ‖X * Y‖ = ‖Y‖ := by
  have h_gram : (X * Y)ᴴ * (X * Y) = Yᴴ * Y := by simp [mul_assoc, ← mul_assoc Xᴴ, hX]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← ofReal_inj, ← trace_star_mul_self_eq_norm_sq,
    h_gram, trace_star_mul_self_eq_norm_sq]

lemma norm_smul_le_of_le_one {X : Matrix n n ℂ} {σ : ℝ} (ρ : ℝ) (hX : ‖X‖ ≤ σ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ‖ρ • X‖ ≤ σ := by
  grw [norm_smul_of_nonneg hρ.1, hρ.2, one_mul, hX]

lemma det_one_add_ne_zero (hX : ‖X‖ < 1) : (1 + X).det ≠ 0 := by
  have h_unit : IsUnit (1 - -X) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  simpa [isUnit_iff_isUnit_det] using h_unit

lemma one_add_mul_inv_one_add (hX : ‖X‖ < 1) : (1 + X) * (1 + X)⁻¹ = 1 :=
  mul_nonsing_inv _ (det_one_add_ne_zero hX).isUnit

lemma inv_one_add_mul_one_add (hX : ‖X‖ < 1) : (1 + X)⁻¹ * (1 + X) = 1 :=
  nonsing_inv_mul _ (det_one_add_ne_zero hX).isUnit

/-- If `X` has Hilbert–Schmidt norm at most `1 / 2`, then `(1 + X)⁻¹` is within `2 * ‖X‖` of `1`. -/
lemma norm_inv_one_add_sub_one_le (hX : ‖X‖ ≤ 2⁻¹) : ‖(1 + X)⁻¹ - 1‖ ≤ 2 * ‖X‖ := by
  set V : Matrix n n ℂ := (1 + X)⁻¹ - 1
  have h_inv : (V + 1) * (1 + X) = 1 := by
    simp [V, inv_one_add_mul_one_add (hX.trans_lt two_inv_lt_one)]
  have h_eq : V = -(X + V * X) := by linear_combination (norm := noncomm_ring) h_inv
  have h_bound : ‖X + V * X‖ ≤ ‖X‖ + ‖V‖ * 2⁻¹ :=
    norm_add_le_of_le le_rfl (norm_mul_le_of_le le_rfl hX)
  rw [← norm_neg, ← h_eq] at h_bound
  linarith

/-- The logarithm of `1 + X`, as the integral of `(1 + s • X)⁻¹ * X` over `[0, 1]`. -/
def logOneAdd (X : Matrix n n ℂ) : Matrix n n ℂ := ∫ s : ℝ in 0..1, (1 + s • X)⁻¹ * X

lemma det_one_add_smul_ne_zero (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + s • X).det ≠ 0 :=
  det_one_add_ne_zero ((norm_smul_le_of_le_one s hX hs).trans_lt two_inv_lt_one)

/-- For `‖X‖ ≤ 1 / 2` the integrand of `logOneAdd X` is continuous at every point of `[0, 1]`. -/
lemma continuousAt_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun t : ℝ ↦ (1 + t • X)⁻¹ * X) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  fun_prop (disch := exact det_one_add_smul_ne_zero hX hs)

/-- For `‖X‖ ≤ 1 / 2` the integrand of `logOneAdd X` is continuous on `[0, 1]`. -/
lemma continuousOn_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) :
    ContinuousOn (fun s : ℝ ↦ (1 + s • X)⁻¹ * X) (Set.uIcc 0 1) :=
  fun _ hs ↦ (continuousAt_inv_one_add_smul_mul hX (by simpa using hs)).continuousWithinAt

/-- For `‖X‖ ≤ 1 / 2` and `0 ≤ s ≤ 1` the integral of `(1 + u • X)⁻¹ * X` over `[0, t]` has
derivative `(1 + s • X)⁻¹ * X` at `t = s`. -/
lemma hasDerivAt_integral_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ ∫ u : ℝ in 0..t, (1 + u • X)⁻¹ * X) ((1 + s • X)⁻¹ * X) s := by
  have h_meas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ (1 + u • X)⁻¹ * X) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    fun_prop
  exact integral_hasDerivAt_right ((continuousOn_inv_one_add_smul_mul hX).mono
      (Set.uIcc_subset_uIcc_left (by simpa using hs))).intervalIntegrable
    ⟨Set.univ, Filter.univ_mem, h_meas.restrict⟩ (continuousAt_inv_one_add_smul_mul hX hs)

lemma commute_inv_one_add_smul (hY : Commute Y X) (s : ℝ) : Commute Y (1 + s • X)⁻¹ := by
  simpa using Matrix.Commute.zpow_right ((Commute.one_right Y).add_right (hY.smul_right s)) (-1)

/-- A matrix that commutes with all values of a continuous function `G` commutes with its
integral. -/
lemma commute_intervalIntegral {G : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hG : ContinuousOn G (Set.uIcc a b)) (hY : ∀ s : ℝ, Commute Y (G s)) :
    Commute Y (∫ s in a..b, G s) :=
  calc Y * ∫ s in a..b, G s = ∫ s in a..b, Y * G s :=
        ((ContinuousLinearMap.mul ℝ _ Y).intervalIntegral_comp_comm hG.intervalIntegrable).symm
    _ = ∫ s in a..b, G s * Y := by simp only [(hY _).eq]
    _ = (∫ s in a..b, G s) * Y :=
        ((ContinuousLinearMap.mul ℝ _).flip Y).intervalIntegral_comp_comm hG.intervalIntegrable

/-- For `‖X‖ ≤ 1 / 2` the function `s ↦ tr (D * (1 + s • X)⁻¹ * X)` is integrable on `[0, 1]`. -/
lemma intervalIntegrable_trace_mul_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) (D : Matrix n n ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ (D * ((1 + s • X)⁻¹ * X)).trace) MeasureTheory.volume 0 1 :=
  (continuous_id.matrix_trace.comp_continuousOn'
    (continuousOn_const.mul (continuousOn_inv_one_add_smul_mul hX))).intervalIntegrable

/-- For `‖X‖ ≤ 1 / 2` the integral of `s ↦ tr (D * (1 + s • X)⁻¹ * X)` over `[0, 1]` is
`tr (D * logOneAdd X)`, where `logOneAdd X` is the integral of `(1 + s • X)⁻¹ * X`. -/
lemma integral_trace_mul_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) (D : Matrix n n ℂ) :
    ∫ s : ℝ in 0..1, (D * ((1 + s • X)⁻¹ * X)).trace = (D * logOneAdd X).trace :=
  -- The continuous linear form `M ↦ tr (D * M)` commutes with the integral.
  (traceLinearMap n ℂ ℂ ∘ₗ .mulLeft ℂ D).toContinuousLinearMap.intervalIntegral_comp_comm
    (continuousOn_inv_one_add_smul_mul hX).intervalIntegrable

/-- If `L` has derivative `L'` at `s` and `L s` commutes with `L t` for all `t ∈ S`, then
`exp (-L t)` has derivative `exp (-L s) * -L'` at `s` within `S`. -/
lemma hasDerivWithinAt_exp_neg_of_commute {L : ℝ → Matrix n n ℂ} {L' : Matrix n n ℂ} {S : Set ℝ}
    {s : ℝ} (hL : HasDerivAt L L' s) (h_comm : ∀ t ∈ S, Commute (L s) (L t)) :
    HasDerivWithinAt (fun t : ℝ ↦ NormedSpace.exp (-L t)) (NormedSpace.exp (-L s) * -L') S s := by
  -- On `S` we have `exp (-L t) = exp (-L s) * exp (L s - L t)`; differentiate `exp` at `0`.
  have h_zero : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (L s - L s) := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)
  have h_near : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-L s) * NormedSpace.exp (L s - L t))
      (NormedSpace.exp (-L s) * -L') s := (h_zero.comp_hasDerivAt s (hL.const_sub _)).const_mul _
  refine h_near.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp)
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).sub_right (h_comm t ht)).neg_left,
    neg_add_eq_sub, sub_sub_cancel_left]

/-- For `‖X‖ ≤ 1 / 2` and `0 ≤ s ≤ 1` the matrix `(1 + s • X)⁻¹ * X` times `1 + s • X` is `X`. -/
lemma inv_one_add_smul_mul_mul_one_add_smul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s • X)⁻¹ * X * (1 + s • X) = X := by
  rw [← (commute_inv_one_add_smul (.refl X) s).eq, mul_assoc,
    nonsing_inv_mul _ (det_one_add_smul_ne_zero hX hs).isUnit, mul_one]

/-- If the Hilbert–Schmidt norm of `X` is at most `1 / 2`, then `logOneAdd X`, the integral of
`(1 + s • X)⁻¹ * X` over `[0, 1]`, is a logarithm of `1 + X`. -/
lemma exp_logOneAdd (hX : ‖X‖ ≤ 2⁻¹) : NormedSpace.exp (logOneAdd X) = 1 + X := by
  -- Put `G s = (1 + s X)⁻¹ X` and `L t = ∫ G over [0, t]`. All these matrices commute, so
  -- `exp (-L t) * (1 + t X)` has derivative zero on `[0, 1]`.
  let G (s : ℝ) : Matrix n n ℂ := (1 + s • X)⁻¹ * X
  let L (t : ℝ) : Matrix n n ℂ := ∫ s in 0..t, G s
  have hL_comm {Y : Matrix n n ℂ} (hY : Commute Y X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Commute Y (L t) :=
    commute_intervalIntegral ((continuousOn_inv_one_add_smul_mul hX).mono
      (Set.uIcc_subset_uIcc_left (by simpa using ht)))
      fun s ↦ (commute_inv_one_add_smul hY s).mul_right hY
  have hLL {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Commute (L s) (L t) := hL_comm (hL_comm (.refl X) hs).symm ht
  have h_exp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun t ↦ NormedSpace.exp (-L t)) (NormedSpace.exp (-L s) * -G s) (Set.Icc 0 1) s :=
    hasDerivWithinAt_exp_neg_of_commute (hasDerivAt_integral_inv_one_add_smul_mul hX hs)
      fun _ ht ↦ hLL hs ht
  have h_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun t ↦ NormedSpace.exp (-L t) * (1 + t • X)) 0 (Set.Icc 0 1) s := by
    have h_line : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X s := by
      -- `using!`: the two instances of the topology on matrices agree only up to defeq.
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const X).const_add (1 : Matrix n n ℂ)
    have h_cancel : G s * (1 + s • X) = X := inv_one_add_smul_mul_mul_one_add_smul hX hs
    refine ((h_exp s hs).fun_mul h_line.hasDerivWithinAt).congr_deriv ?_
    simp [mul_assoc, h_cancel]
  have h_const : NormedSpace.exp (-L 1) * (1 + (1 : ℝ) • X) =
      NormedSpace.exp (-L 0) * (1 + (0 : ℝ) • X) :=
    eq_of_norm_sub_le_zero (norm_image_sub_le_of_norm_deriv_le_segment_01' h_deriv (by simp))
  have h_exp_inv : NormedSpace.exp (logOneAdd X) * NormedSpace.exp (-logOneAdd X) = 1 := by
    simp [← Matrix.exp_add_of_commute _ _ (Commute.refl (logOneAdd X)).neg_right]
  exact left_inv_eq_right_inv h_exp_inv (by simpa [L, G, logOneAdd] using h_const)

/-- If `P` is an orthogonal projection and `X` has Hilbert–Schmidt norm at most `ρ`, then so has
`P * X`. -/
lemma norm_proj_mul_le (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖P * X‖ ≤ ρ := by
  -- `2 * P - 1` is unitary, and `2 • (P * X) = (2 * P - 1) * X + X`.
  have h_two : (2 : ℝ) • (P * X) = (2 * P - 1) * X + X := by
    rw [sub_mul, one_mul, sub_add_cancel, two_mul, add_mul, two_smul]
  have h_sum : 2 * ‖P * X‖ ≤ ‖X‖ + ‖X‖ := by
    grw [← norm_smul_of_nonneg zero_le_two, h_two, norm_add_le,
      frobenius_norm_mul_of_unitary hP.two_mul_sub_one_mem_unitary.1]
  linarith

/-- The diagonal matrix whose entry at `i` is `1` if `p i` holds and `0` otherwise. It is the
coordinate projection onto the indices satisfying `p`. -/
def coordProj (p : n → Prop) [DecidablePred p] : Matrix n n ℂ :=
  diagonal fun i : n ↦ if p i then 1 else 0

lemma isStarProjection_coordProj (p : n → Prop) [DecidablePred p] :
    IsStarProjection (coordProj p) := by
  simp [isStarProjection_iff', coordProj, star_eq_conjTranspose, Pi.star_def, ← ite_and, apply_ite]

/-- Replacing some entries of a matrix by `0` does not increase its Hilbert–Schmidt norm. -/
lemma norm_entryMask_le {n : Type} [Fintype n] {X : Matrix n n ℂ} {r : n → n → Prop}
    [DecidableRel r] : ‖entryMask r X‖ ≤ ‖X‖ := by
  simp only [frobenius_norm_def]
  gcongr with i _ j _
  by_cases hij : r i j <;> simp [hij]

/-- If `X` has Hilbert–Schmidt distance less than `1` from the identity, then the real spectrum of
`X + star X` is positive. -/
lemma pos_of_mem_spectrum_add_star (h_near : ‖X - 1‖ < 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (X + star X)) : 0 < x := by
  -- For real `x ≤ 0`, up to the factor `x - 2` the matrix `x - (X + star X)` is `1 - W` with
  -- `‖W‖ < 2 / (2 - x) ≤ 1`, hence invertible.
  by_contra! h_nonpos
  have h_pos : 0 < 2 - x := by linarith
  let W : Matrix n n ℂ := (2 - x)⁻¹ • (1 - X - star (X - 1))
  have hW : ‖W‖ < 1 := by
    rw [norm_smul_of_nonneg (inv_pos.2 h_pos).le, inv_mul_lt_one₀ h_pos]
    grw [norm_sub_le, norm_star, norm_sub_rev 1 X]
    linarith
  have h_eq : algebraMap ℝ (Matrix n n ℂ) x - (X + star X) = (x - 2) • (1 - W) := by
    simp only [W, Algebra.algebraMap_eq_smul_one, star_sub, star_one]
    match_scalars <;> field
  rw [spectrum.mem_iff, h_eq] at hx
  exact hx ((isUnit_one_sub_of_norm_lt_one hW).smul (Units.mk0 (x - 2) (by linarith)))

end New.DiscreteSeries

end FrobeniusNormTools

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartExistence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt coefficients, the Frobenius group action and existence of Kummer charts

Let Λ = `New.Lift.WittFq f` be the ring of Witt vectors of the field with p^f elements inside O^♭,
with p implicit, and let θ be Fontaine's map from A_inf to O_C. The group ℤ × Γ acts on O^♭, A_inf
and W(C^♭), where (n, g) acts as φ^n j(g) and φ is the bijective Frobenius. A local field is given
by `Γ : GroupOverGp p`, a group with a homomorphism j = `toGp` to `Gp p` of open image; the field is
the subfield of ℚ̄_p fixed by the image. Every such field has a Kummer chart: a chart
S = Λ⟦z⟧ ⊂ A_inf with a subgroup Γ' of Γ of index prime to p, such that j(Γ') fixes Λ and θ(z) and
moves z to every [ε]^l z.

## Main definitions and results

* `New.Lift.wittToQpBar`: the restriction of θ to Λ, with values in the algebraic closure of
  `ℚ_[p]`; it is injective (`New.Lift.wittToQpBar_injective`).
* `New.Lift.FrobGroup`: the group ℤ × Γ, with Frobenius `New.Lift.FrobGroup.φ`.
* `New.Lift.KummerChart`: a Kummer chart; `New.Lift.KummerChart.IsUnramified`: it is unramified.
* `New.Lift.exists_kummerChart`: every such field has a Kummer chart, with ef the degree of the
  field.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Lift.Chart`: A Λ-algebra map Λ[[X]] → A_inf with image S, sending X to a non-unit Teichmüller
  lift z and a series X^e A + p, A a unit, to an element E that generates ker θ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`
for sources.
-/

noncomputable section

namespace New.Lift

/-! ## Embedding the Witt coefficients in ℚ̄_p by θ -/

/-! ## Frobenius and Galois actions, and Teichmüller roots of unity -/

section FrobeniusGroup

open _root_.GRHReadable.New.Period _root_.WittVector _root_.MulSemiringAction _root_.HasEnoughRootsOfUnity _root_.GRHReadable.New.Period.OFlat

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

/-! ### The action of ℤ × Γ -/

lemma FrobGroup.phi_pow_smul (n : ℕ) (x : Ainf) : φ ^ n • x = frobEnd^[n] x := by
  simp [← funext phi_smul_ainf]

/-! ### Teichmüller roots of unity -/

end FrobeniusGroup

/-!
## Existence of Kummer charts

Here z = [u] is the Teichmüller lift of some u in O^♭, and `epsTilt` is ε = (1, ζ_p, ζ_{p²}, …).

* `New.Lift.exists_smul_teichmuller_eq`: the compactness step from roots of π to compatible towers
  of roots.
-/

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

section DiagonalTensor

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New _root_.GRHReadable.New.Period

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ') (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'')
  {R R' : Type*} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R WittCFlat] [Semiring R']
  [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

namespace New.Lift.DiagTensor

instance instSMulDistribClassFrobGroupOfWittCFlat [SMul (FrobGroup Γ) R] [SMulDistribClass (FrobGroup Γ) R WittCFlat] :
    SMulDistribClass (FrobGroup Γ) R (DiagTensor ρ) where
  smul_distrib_smul m r x := by
    induction x using DiagTensor.induction with
    -- both sides are pure tensors with second factor `ρ.ρ (FrobGroup.snd m) t`
    | h_mk a t => exact congrArg (mk · _) (smul_distrib_smul m r a)
    | h_add x y hx hy => rw [smul_add, smul_add, smul_add, smul_add, hx, hy]

end New.Lift.DiagTensor

end DiagonalTensor

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.FinitePlaceDensity
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Adelic.Adeles.Basic` and
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

section Local

variable (A : Type) [SemilocalField A] [StarRing A]

/-- A finite place: a place `A` with its ring of integers `integers`, the subring `O` of the
semilocal field `A`. The subring `integers` is open and compact of volume `1`, is stable under
conjugation and locally a valuation ring (`New.IsAdelic`), and is self-dual for the character `ψ`.
The data of the place are normalised to `integers`: the element `element` of trace `1` is integral,
`skewUnit` is a unit of `integers`, the Plancherel constant `kernelBound` is `1`, and the skew
elements of `integers` have `skewMeasure` `1`. The modulus `modulus x` is the inverse of the
generalised index of `x integers` in `integers`. -/
class IntegralPlace extends Place A, isAdelic : IsAdelic (A := A) O where
  /-- The element `element` of trace `1` is integral. -/
  element_mem : element ∈ O
  /-- The skew unit is integral. -/
  skewUnit_mem : skewUnit.val ∈ O
  /-- The inverse of the skew unit is integral. -/
  skewUnit_inv_mem : skewUnit⁻¹.val ∈ O
  /-- The bound in the Plancherel kernel is `1`. -/
  kernelBound_eq_one : kernelBound = 1
  /-- The integral skew elements have measure `1`. -/
  skewMeasure_setOf_mem : skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1
  /-- The ring of integers `R = O` is self-dual for `ψ`: the character `r ↦ ψ (r * a)` is trivial on
  `R` if and only if `a ∈ R`. -/
  self_dual (a : A) : (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O
  /-- The modulus `modulus x` is the inverse of the generalised index of `x integers` in
  `integers`. -/
  modulus_eq_inv_genIndex (x : A) : modulus x = (ENNReal.ofReal (genIndex x))⁻¹

variable {A}

namespace IntegralPlace

/-- The ring of integers of the finite place: the compact open subring O of A. -/
abbrev integers [IntegralPlace A] : Subring A := O

variable [P : IntegralPlace A]

/-- The data of a finite place are normalised to its ring of integers: `element`, `skewUnit` and its
inverse are integral, `kernelBound` is `1`, and the integral skew elements have measure `1`. -/
theorem data_normalised :
    P.element ∈ O ∧
    P.skewUnit.val ∈ O ∧
    P.skewUnit⁻¹.val ∈ O ∧
    P.kernelBound = 1 ∧
    P.skewMeasure {b : skewAdjoint A | b.val ∈ O} = 1 :=
  ⟨element_mem, skewUnit_mem, skewUnit_inv_mem, kernelBound_eq_one, skewMeasure_setOf_mem⟩

/-! ### Volumes of fractional ideals and lattices -/

/-- For a unit `u` of `A`, the set `u⁻¹ R` has volume `(modulus u)⁻¹`, where `R` is the ring of
integers (the subring `O`) and `modulus` the modulus of the place `P`. -/
@[simp]
theorem volume_setOf_mul_mem (u : Aˣ) : volume {x : A | u.val * x ∈ integers} =
  (P.modulus u)⁻¹ := by
  calc volume {x : A | u.val * x ∈ integers} = Measure.map (u.val * ·) volume
         (P.integers : Set A) :=
        (map_apply (measurable_const_mul u.1) isCompact_O.measurableSet).symm
    _ = (P.modulus u)⁻¹ := by simp [P.map_mul_volume, volume_O]

/-- For a unit `c` of `A` that lies in `R`, the set `c R` is an ideal of `R` of finite index
`(modulus c)⁻¹`. -/
theorem exists_ideal_cardQuot_eq (c : Aˣ) (hc_mem : ↑c ∈ P.integers) :
    ∃ I : Ideal P.integers,
      I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧
      I.cardQuot = (P.modulus c)⁻¹ := by
  -- Take `I = c R`. Its index is `genIndex c`, which is not zero and equals `(P.modulus c)⁻¹`.
  have h_index : (Submodule.cardQuot (Ideal.span {(⟨c, hc_mem⟩ : P.integers)}) : ℝ) = genIndex
    c.1 := by
    simp [genIndex_eq_card isOpen_O, Submodule.cardQuot_apply, hc_mem, isCompact_O]
  refine ⟨.span {⟨c, hc_mem⟩}, mod_cast h_index.trans_ne (genIndex_pos c).ne', ?_, ?_⟩
  · simp [Set.ext_iff, ← range_comp, Submodule.span_singleton_eq_range, ← c.eq_mul_inv_iff_mul_eq,
      mul_comm]
  · rw [modulus_eq_inv_genIndex, inv_inv, ← h_index, ofReal_natCast]

/-- For a self-adjoint unit `u`, the skew elements of `u⁻¹ O` have measure
`modulus u ^ (-1 / 2)`. -/
lemma skewMeasure_setOf_mul_mem (u : Aˣ) (h : star u.val = u) :
    P.skewMeasure {b : skewAdjoint A | u * b.val ∈ integers} = (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ := by
  -- Evaluate `map_skewMeasure_mul_unit` on the integral skew elements, which have measure 1. As
  -- `element + star element = 1`, `star u = u` and `b` is skew, `skewPart` sends `element * u * b`
  -- to `u * b`.
  have h_scale : P.skewMeasure ((fun b ↦ skewPart (P.element * u * b.1)) ⁻¹' {b | b.1 ∈ P.integers})
    =
      ((P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • P.skewMeasure) {b | b.1 ∈ P.integers} := by
    rw [← map_skewMeasure_mul_unit u h]
    exact (map_apply (by fun_prop) isOpen_O.preimage_val.measurableSet).symm
  have h_part (b : skewAdjoint A) : P.element * u * b.1 - star (P.element * u * b.1) = u * b.1 := by
    simp [h, ← add_mul, skewAdjoint.star_val_eq]
  simpa only [preimage, mem_ofPred_eq, SetLike.mem_coe, h_part, Measure.smul_apply,
    skewMeasure_setOf_mem, smul_eq_mul, mul_one] using h_scale

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- The lattice of integral vectors is open and compact, of volume `1`. -/
theorem isOpen_isCompact_volume_intVectors :
    let L : Set (ι → A) := intVectors P.integers ι
    IsOpen L ∧ IsCompact L ∧ volume L = 1 := by
  have h_eq : (intVectors P.integers ι : Set (ι → A)) = univ.pi fun _ : ι ↦
    (P.integers : Set A) := by
    simp [Set.ext_iff, intVectors]
  refine ⟨isOpen_intVectors isOpen_O, ?_, by simp [h_eq, volume_pi_pi, volume_O]⟩
  simpa [h_eq] using isCompact_univ_pi fun _ : ι ↦ isCompact_O

/-- A set that contains `u R` has volume at least `modulus u`. -/
theorem modulus_le_volume {u : Aˣ} {S : Set A} (h_mul_mem : ∀ r ∈ P.integers, u * r ∈ S) :
    P.modulus u ≤ volume S := by
  calc P.modulus u = volume {x | u⁻¹.1 * x ∈ P.integers} := by simp [modulus_inv]
    _ ≤ volume S := measure_mono fun x hx ↦ by simpa using h_mul_mem _ hx

/-- A unit of `A` that lies in `R` has modulus at most `1`. -/
theorem modulus_le_one (u : Aˣ) (hu_mem : u.val ∈ integers) : P.modulus u ≤ 1 := by
  simp [modulus_eq_inv_genIndex, one_le_genIndex hu_mem]

/-- The determinant of a matrix in `GL(R)` has modulus `1`. -/
theorem modulus_det_eq_one {V : GL ι A} (hV : V ∈ intGL ι P.integers) : modulus V.val.det = 1 := by
  simp [modulus_eq_inv_genIndex, genIndex_det_eq_one isOpen_O, hV, isCompact_O]

/-! ### The content of a vector -/

/-- Content: if some entry of `p` is a unit of `A`, there are a unit `t` of `A` and a row `r` over
`integers` with `r ⬝ᵥ p = t` such that `c • p` is integral exactly when `t * c ∈ integers`. -/
theorem exists_content {p : ι → A} {i : ι} (h_unit : IsUnit (p i)) :
    ∃ t : Aˣ, ∃ r ∈ intVectors integers ι,
      r ⬝ᵥ p = t ∧
      ∀ c : A, (∀ j : ι, c * p j ∈ integers) ↔ t * c ∈ integers := by
  -- Hermite form of the column `p`: there is `V` in `GL(O)` such that `p` is a scalar times column
  -- `i` of `V`, the scalar being the product of row `i` of `V⁻¹` with `p`.
  obtain ⟨V, (hV : V ∈ intGL ι P.integers), _, -,
      (h_column : replicateCol Unit p = V.val.submatrix id (Embedding.punit i) * _), rfl⟩ :=
    P.isAdelic.isValuationPair.hermite (.punit i) (replicateCol Unit p)
  have h_col (j : ι) : p j = V.1 j i * V⁻¹.1 i ⬝ᵥ p := by
    simpa [mul_apply, dotProduct, Embedding.punit, -coe_units_inv] using congrFun₂ h_column j ()
  -- The scalar divides the unit `p i`, so it is a unit `t`.
  have h_prod_unit : IsUnit (V.1 i i * V⁻¹.1 i ⬝ᵥ p) := by rwa [← h_col i]
  obtain ⟨t, ht⟩ : IsUnit (V⁻¹.1 i ⬝ᵥ p) := isUnit_of_mul_isUnit_right h_prod_unit
  refine ⟨t, V⁻¹.1 i, hV.isIntMatrix_inv i, ht.symm, fun c ↦ ⟨fun hc ↦ ?_, fun hc j ↦ ?_⟩⟩
  · have h_apply : (V⁻¹.1 *ᵥ c • p) i = t * c := by
      simp [mulVec, ht, mul_comm c, -coe_units_inv]
    rw [← h_apply]
    exact hV.isIntMatrix_inv.mulVec (v := c • p) hc i
  · have h_int : V.1 j i * (t * c) ∈ integers := mul_mem (hV.isIntMatrix j i) hc
    simpa [h_col j, ht, mul_comm c, mul_assoc] using h_int

/-- The volume of the set of c in A with cp integral if the entry p_i is a unit of A, and ∞
otherwise. -/
noncomputable def contentIndex (i : ι) (p : ι → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (p i), volume {c : A | ∀ j : ι, c * p j ∈ integers}

omit [DecidableEq ι] in
/-- The content index at `i` is a measurable function of the vector. -/
@[fun_prop]
theorem measurable_contentIndex {i : ι} : Measurable (P.contentIndex i) := by
  classical
  unfold contentIndex
  simp_rw [iInf_eq_if]
  -- Where `p i` is a unit, the value is the volume of a fibre of the set of `(c, p)` with `c • p`
  -- integral; elsewhere it is constant.
  have h_units : MeasurableSet {p : ι → A | IsUnit (p i)} :=
    measurableEmbedding_units_val.measurableSet_range.preimage (by fun_prop)
  have h_integral : MeasurableSet {q : A × (ι → A) | ∀ j, q.1 * q.2 j ∈ integers} :=
    measurable_smul isOpen_isCompact_volume_intVectors.1.measurableSet
  exact .ite h_units (measurable_measure_prodMk_right h_integral) measurable_const

/-- Let ζ_O(μ) ≤ 2, V ∈ GL_ι(O), β a unit, and single out the coordinates indexed by κ of Vᴴw,
through σ. Suppose |κ| = s + k with k ≥ μ, and put d = |n| + k, so that d = |ι| − s. The integral of
the s-th power of the content index (`New.Floors.IntegralPlace.contentIndex`) of these coordinates
over the w with βw integral is at most ζ_O(μ)·md(β)^(−d), where md is the modulus, O is the ring of
integers, GL_ι(O) is `intGL ι integers` and ζ_O is `New.idealZeta integers`. -/
theorem lintegral_contentIndex_pow_le {s μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2) {n : Type*}
    {k d : ℕ} [Fintype n] (σ : n ⊕ κ ≃ ι) (i : κ) {V : GL ι A} (β : Aˣ) (hV : V ∈ intGL ι integers)
    (hd : card n + k = d ∧ card κ = s + k ∧ μ ≤ k) :
    ∫⁻ w : ι → A in {w : ι → A | ∀ j : ι, β.val * w j ∈ integers},
        contentIndex i (fun j : κ ↦ (V.valᴴ *ᵥ w) (σ (inr j))) ^ s ≤
      idealZeta P.integers μ * (P.modulus β)⁻¹ ^ d := by
  classical
  -- Put `y = Vᴴ w`, a change of variables that keeps the volume. If the singled out coordinates of
  -- `y` have content `t`, those of `β y` lie in the ideal `I = t β O`. Sum over `I`: by
  -- `lintegral_le_idealZeta_mul` it is enough to bound `[O : I] ^ μ` times the integrand times the
  -- volume of the box of `I`.
  obtain ⟨rfl, (hκ_card : card κ = s + k), (hμ_le : μ ≤ k)⟩ := hd
  have h_vol : MeasurePreserving V.1ᴴ.mulVec :=
    ⟨by fun_prop, by simp [P.map_mulVec_volume, modulus_det_eq_one, hV]⟩
  let box (I : Ideal P.integers) : Set (ι → A) :=
    univ.pi fun i ↦ (β.1 * ·) ⁻¹' ite (σ.symm i).isLeft ↑P.integers (integers.subtype '' I)
  refine lintegral_le_idealZeta_mul hμ (fun I ↦ V.1ᴴ.mulVec ⁻¹' box I) ?_
  filter_upwards [h_vol.quasiMeasurePreserving.ae (tendsto_eval_ae_ae.eventually ae_isUnit)]
    with w (hw_unit : IsUnit ((V.1ᴴ *ᵥ w) (σ (inr i)))) hw_int
  obtain ⟨t, -, -, -, (ht : ∀ c : A, (∀ j : κ, c * (V.1ᴴ *ᵥ w) (σ (inr j)) ∈ integers) ↔ t * c ∈
    integers)⟩ :=
    exists_content (p := fun j ↦ (V.1ᴴ *ᵥ w) (σ (inr j))) hw_unit
  have hy_int (j : ι) : β.1 * (V.1ᴴ *ᵥ w) j ∈ P.integers := by
    simpa [mulVec_smul] using hV.isIntMatrix.conjTranspose.mulVec (v := β.1 • w) hw_int j
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ := exists_ideal_cardQuot_eq (t * β) (by simp [← ht, hy_int])
  have h_box_eq : box I = univ.pi fun j : ι ↦
      (β.1 * ·) ⁻¹' ite (σ.symm j).isLeft ↑P.integers {x : A | (t * β)⁻¹.1 * x ∈ integers} := by
    simp only [box, hI_eq]
  refine ⟨I, hI_ne, by simp [h_box_eq, reindex_equiv σ, mul_mul_mul_comm, hy_int, ht], ?_⟩
  have h_index : contentIndex i (fun j ↦ (V.1ᴴ *ᵥ w) (σ (inr j))) = (P.modulus t)⁻¹ := by
    simp only [contentIndex, iInf_pos hw_unit, ht, volume_setOf_mul_mem]
  have h_box : volume (box I) = (P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k) := by
    simp [h_box_eq, volume_pi_pi, ← σ.prod_comp, preimage, mul_mul_mul_comm, modulus_inv, hκ_card]
  -- In the product of the indices of `I` and of the content with the volume of the box, the powers
  -- of `modulus t` cancel.
  grw [hμ_le, hI_card, h_vol.measure_preimage_le, h_box, h_index]
  · calc
      _ = ((P.modulus t)⁻¹ * (P.modulus β)⁻¹) ^ k *
          ((P.modulus t)⁻¹ ^ s * ((P.modulus β)⁻¹ ^ card n * P.modulus t ^ (s + k))) := by
        simp [ENNReal.mul_inv]
      _ = (P.modulus β)⁻¹ ^ (card n + k) * (P.modulus t * (P.modulus t)⁻¹) ^ (s + k) := by ring
      _ ≤ (P.modulus β)⁻¹ ^ (card n + k) := by grw [(P.modulus t).mul_inv_le_one, one_pow, mul_one]
  · exact_mod_cast hI_ne.pos

end IntegralPlace

end Local

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

/-! ### Cosets of congruence subgroups -/

/-- The group of units of R, as a subset of A. -/
def intUnits : Set A := {u ∈ P.integers | ∃ v : Aˣ, v⁻¹.val ∈ integers ∧ v = u}

end IntegralPlace

/-! ### Fourier inversion for local densities -/

section Inversion

open _root_.Filter _root_.Topology _root_.GRHReadable.NNReal _root_.NNReal
variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]
  {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- Duality on the skew elements. Let `u` be a hermitian unit, `y` hermitian, and `ψ` trivial on
traces. Then `b ↦ ψ (e b y)` is trivial on the skew `b` with `u b` integral if and only if `u⁻¹ δ y`
is integral, that is, lies in the ring of integers `O` of the place. Here `e = P.element`,
`e + ē = 1` and `δ = P.skewUnit`. -/
lemma IntegralPlace.psi_skew_eq_one_iff {u : Aˣ} (hu : star u.1 = u) {y : A} (hy : star y = y)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) :
    (∀ b : skewAdjoint A, u * b.1 ∈ O → P.ψ (P.element * b * y) = 1) ↔
      u⁻¹.1 * (P.skewUnit * y) ∈ O := by
  have hu' : star u⁻¹.1 = u⁻¹.1 := by simp [← Units.coe_star_inv, (Units.ext hu : star u = u)]
  set v : A := u⁻¹.1 * (P.skewUnit * y) with hv
  have v_skew : star v = -v := by simp [hv, hu', hy, P.star_skewUnit, mul_comm, mul_left_comm]
  refine ⟨fun h ↦ (P.self_dual v).1 fun r hr ↦ ?_, fun hv_int b hb ↦ ?_⟩
  · -- Take `b = u⁻¹ δ (r + r̄)`; then `r v` is `e b y` plus a trace.
    let b : skewAdjoint A := skewPart (u⁻¹.1 * (r * P.skewUnit))
    have hb : b.1 = u⁻¹.1 * ((r + star r) * P.skewUnit) := by
      simp only [b, star_mul', hu', P.star_skewUnit]
      ring
    have b_int : u * b.1 ∈ O := by
      rw [hb, u.mul_inv_cancel_left]
      exact mul_mem (add_mem hr (P.isAdelic.star_mem hr)) P.skewUnit_mem
    have h_split : r * v = P.element * b * y +
      (star P.element * r * v + star (star P.element * r * v)) := by
      rw [hb, star_mul', star_mul', star_star, v_skew, hv]
      linear_combination (-r * (u⁻¹.1 * (P.skewUnit * y))) * P.element_add_star
    rw [h_split, P.ψ.map_add_eq_mul, h b b_int, hψ, mul_one]
  · -- `e b y` is the integral element `e δ⁻¹ (u b)` times `v`.
    have h_split : P.element * b * y = P.element * P.skewUnit⁻¹.1 * (u * b.1) * v := by
      rw [hv]
      linear_combination (-P.element * b * y * (u * u⁻¹.1)) * P.skewUnit.inv_mul -
        P.element * b * y * u.mul_inv
    rw [h_split]
    exact (P.self_dual v).2 hv_int _ (mul_mem (mul_mem P.element_mem P.skewUnit_inv_mem) hb)

/-- Orthogonality of characters. Integrate `∫ f(x) ψ(e b (x* J x − α)) dx` over the skew elements
`b` with `u b` integral, with respect to `P.skewMeasure`. The result is the `P.skewMeasure`-measure
of these `b` times the mass of `f` on the slab where `u⁻¹ δ (x* J x − α)` is integral. Here `f ≥ 0`
is continuous of compact support, `J`, `u` and `α` are hermitian, `ψ` is trivial on traces,
`δ = P.skewUnit` is the skew unit of the place, `e = P.element` with `e + ē = 1`, and integral means
in the ring of integers `O` of the place. -/
lemma IntegralPlace.setIntegral_eq_slab (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (h_supp : HasCompactSupport f) {u : Aˣ}
    (hu : star u.1 = u) {α : A} (hα : star α = α) :
    ∫ b : skewAdjoint A in {b : skewAdjoint A | u * b.1 ∈ O},
        ∫ x : κ → A, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂volume ∂P.skewMeasure =
      (P.skewMeasure {b : skewAdjoint A | u * b.1 ∈ O} *
        ∫⁻ x : κ → A in {x : κ → A | u⁻¹.1 * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O},
          f x).toReal := by
  classical
  let M : AddSubgroup (skewAdjoint A) :=
    P.integers.toAddSubgroup.comap ((AddMonoidHom.mulLeft u.1).comp (skewAdjoint A).subtype)
  have M_open : IsOpen (M : Set (skewAdjoint A)) :=
    isOpen_O.preimage (continuous_subtype_val.const_mul _)
  have coe_M : (M : Set (skewAdjoint A)) = {b : skewAdjoint A | u.1 * b.1 ∈ O} := rfl
  have M_fin : P.skewMeasure M ≠ ∞ := by simp [coe_M, P.skewMeasure_setOf_mul_mem u hu]
  have : IsFiniteMeasure (P.skewMeasure.restrict M) := isFiniteMeasure_restrict.2 M_fin
  let slab : Set (κ → A) := {x | u⁻¹.1 * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O}
  have slab_meas : MeasurableSet slab := isOpen_O.measurableSet.preimage (by fun_prop)
  have f_int : Integrable fun x ↦ (f x : ℝ) :=
    (NNReal.continuous_coe.comp hf).integrable_of_hasCompactSupport (h_supp.comp_left rfl)
  have h_int : Integrable (uncurry fun (b : skewAdjoint A) (x : κ → A) ↦
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)))
        ((P.skewMeasure.restrict M).prod volume) :=
    (f_int.comp_snd _).mono' (by fun_prop) (by simp [uncurry])
  -- For fixed `x` the character of `M` is trivial exactly on the slab.
  have inner (x : κ → A) :
      ∫ b in M, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure =
      (P.skewMeasure.real M * slab.indicator (fun x ↦ (f x : ℝ)) x : ℝ) := by
    have hy : star (star x ⬝ᵥ J *ᵥ x - α) = star x ⬝ᵥ J *ᵥ x - α := by
      simp [star_dotProduct_mulVec_comm hJ, hα]
    have h_char (b b' : skewAdjoint A) :
        P.ψ (P.element * ↑(b + b') * (star x ⬝ᵥ J *ᵥ x - α)) =
          P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) *
            P.ψ (P.element * b'.1 * (star x ⬝ᵥ J *ᵥ x - α)) := by
      rw [AddSubgroup.coe_add, mul_add, add_mul, P.ψ.map_add_eq_mul]
    rw [integral_const_mul, setIntegral_char M_open h_char]
    have h_triv : (∀ b ∈ M, P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) = 1) ↔ x ∈ slab :=
      psi_skew_eq_one_iff hu hy hψ
    simp only [h_triv]
    by_cases hx : x ∈ slab <;> simp [hx, mul_comm (f x : ℂ)]
  calc
    _ = ∫ x, ∫ b in M, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure :=
      integral_integral_swap h_int
    _ = (P.skewMeasure.real M * ∫ x in slab, (f x : ℝ) : ℝ) := by
      simp only [inner, integral_complex_ofReal, integral_const_mul, integral_indicator slab_meas]
    _ = _ := by
      change _ = ((P.skewMeasure M * ∫⁻ x in slab, (f x : ℝ≥0∞)).toReal : ℂ)
      rw [toReal_mul, lintegral_coe_eq_integral _ f_int.restrict,
        toReal_ofReal (integral_nonneg fun x ↦ (f x).coe_nonneg), Measure.real]

/-- Let the family `l` of measures on the quadrics, indexed by skew elements, disintegrate Haar
measure along `x ↦ x* J x`, let `δ = P.skewUnit` and let `t` be skew. For continuous `f ≥ 0`, the
mass of `f` on the slab where `c δ (x* J x - δ⁻¹ t)` is integral is the integral of the masses of
`f` on the quadrics with index `t + b`, over the skew `b` with `c b` integral. -/
lemma Place.IsDisintegration.setLIntegral_slab (h : P.IsDisintegration volume J l)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (c : A) (t : skewAdjoint A) :
    ∫⁻ x : κ → A in {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t)) ∈ O},
      f x =
      ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | c * b.1 ∈ O},
        ∫⁻ x : κ → A, f x ∂l (b + t) ∂P.skewMeasure := by
  let W : Set A := {a | c * (P.skewUnit * (a - P.skewUnit⁻¹.1 * t)) ∈ O}
  have W_meas : MeasurableSet W := isOpen_O.measurableSet.preimage (by fun_prop)
  have mem_W (b : skewAdjoint A) : P.skewUnit⁻¹.1 * (b.1 + t.1) ∈ W ↔ c * b.1 ∈ O := by
    simp [W, ← mul_sub]
  -- Write both restrictions as indicators; both sets are preimages of the open set `O`.
  have slab_meas : MeasurableSet
      {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t)) ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  have cut_meas : MeasurableSet {b : skewAdjoint A | c * b.1 ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  rw [← lintegral_indicator slab_meas, ← lintegral_indicator cut_meas]
  calc
    _ = ∫⁻ x, W.indicator 1 (star x ⬝ᵥ J *ᵥ x) * f x := by simp [W, indicator]
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.1 * b.1) * f x ∂l b ∂P.skewMeasure :=
      h.lintegral_eq (fun p ↦ W.indicator 1 p.1 * f p.2) (by fun_prop (disch := exact W_meas))
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.1 * (b + t).1) * f x ∂l (b + t) ∂P.skewMeasure :=
      (lintegral_add_right_eq_self _ t).symm
    _ = _ := lintegral_congr fun b ↦ by
      by_cases hb : c * b.1 ∈ O <;> simp [indicator, mem_W, hb]

/-- The mean of a continuous function over the skew elements `t + b` with `b ∈ y ȳ O` tends to its
value at `t` as the unit `y` tends to zero. The factor, the measure of the `b` with `y ȳ b ∈ O`, is
the inverse of the measure of the skew elements of `y ȳ O`. -/
lemma IntegralPlace.tendsto_average_skew {g : skewAdjoint A → ℝ≥0∞} (hg : Continuous g)
    (t : skewAdjoint A) :
    Tendsto (fun y : Aˣ ↦ P.skewMeasure {b : skewAdjoint A | (y * star y).1 * b.1 ∈ O} *
        ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O},
          g (b + t) ∂P.skewMeasure)
      (comap Units.val (𝓝 0)) (𝓝 (g t)) := by
  have u_star (y : Aˣ) : star (y * star y).1 = (y * star y).1 := by simp [mul_comm]
  have u_inv_star (y : Aˣ) : star (y * star y)⁻¹.1 = (y * star y)⁻¹.1 := by
    simp [← Units.coe_star_inv, mul_comm]
  -- The two sets have reciprocal measures, so the mean of a constant is that constant.
  have mean_const (y : Aˣ) (a : ℝ≥0∞) : P.skewMeasure {b | (y * star y).1 * b.1 ∈ O} *
      ∫⁻ _ in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O}, a ∂P.skewMeasure = a := by
    rw [setLIntegral_const, P.skewMeasure_setOf_mul_mem _ (u_star y),
      P.skewMeasure_setOf_mul_mem _ (u_inv_star y), P.modulus_inv, ENNReal.inv_rpow, inv_inv]
    -- The goal is `r⁻¹ * (a * r) = a` with `r = modulus (y * star y) ^ (1 / 2)`.
    rw [mul_left_comm, ENNReal.inv_mul_cancel (by simp) (by simp [mul_eq_top]), mul_one]
  -- The values of `g` on these elements lie in any given neighbourhood of `g t` if `y` is small.
  have near {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (g t)) : ∀ᶠ y : Aˣ in comap Units.val (𝓝 0),
      ∀ b : skewAdjoint A, (y * star y)⁻¹.1 * b.1 ∈ O → g (b + t) ∈ V := by
    have h_cont : Continuous fun z : A × A ↦
        g (skewPart (P.element * (z.1 * star z.1) * z.2) + t) := by fun_prop
    have small : ∀ᶠ y in 𝓝 (0 : A), ∀ r ∈ (P.integers : Set A),
        g (skewPart (P.element * (y * star y) * r) + t) ∈ V := by
      refine isCompact_O.eventually_forall_of_forall_eventually fun r _ ↦ ?_
      -- At `y = 0` the argument of `g` is `t`.
      exact h_cont.tendsto' (0, r) (g t) (congrArg g (by ext; simp)) hV
    filter_upwards [tendsto_comap small] with y hy b hb
    have b_eq : skewPart (P.element * (y * star y).1 * ((y * star y)⁻¹.1 * b.1)) = b := by
      ext
      rw [mul_assoc, Units.mul_inv_cancel_left]
      simp [skewAdjoint.star_val_eq, ← add_mul]
    rw [← b_eq]
    exact hy _ hb
  have ball_meas (y : Aˣ) : MeasurableSet {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a', ha_lt, ha'_lt⟩ : ∃ a' : ℝ≥0∞, a < a' ∧ a' < g t := exists_between ha
    filter_upwards [near (Ioi_mem_nhds ha'_lt)] with y hy
    refine ha_lt.trans_le ?_
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _
  · obtain ⟨a', ha'_lt, ha_lt⟩ : ∃ a' : ℝ≥0∞, g t < a' ∧ a' < a := exists_between ha
    filter_upwards [near (Iio_mem_nhds ha'_lt)] with y hy
    refine lt_of_le_of_lt ?_ ha_lt
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _

/-- Fourier inversion for local densities. Let the measures `l b`, indexed by skew `b`, disintegrate
Haar measure along `x ↦ x* J x` for a hermitian `J`, let `ψ` be trivial on traces, and let `f ≥ 0`
be continuous of compact support. Put `δ = P.skewUnit` and let `t` be skew. If the function
`b ↦ ∫ f(x) ψ(e b (x* J x - δ⁻¹ t)) dx` is integrable on the skew elements, its integral, the
density of `f` at `δ⁻¹ t`, is the integral of `f` against `l t`. Here `e = P.element` and
`e + ē = 1`. -/
theorem IntegralPlace.integral_skewMeasure_eq_toReal_lintegral (h : P.IsDisintegration volume J l)
    (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))) P.skewMeasure) :
    ∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
      ∂volume ∂P.skewMeasure = (∫⁻ x : κ → A, f x ∂l t).toReal := by
  -- Cut the frequency to `y ȳ b ∈ O`. The cut integral is the mean of the masses of the quadrics
  -- with index in `t + y ȳ O`. Let the unit `y` tend to zero.
  obtain ⟨(mass_cont : Continuous fun b : skewAdjoint A ↦ ∫⁻ x, f x ∂l b),
      (mass_fin : ∀ b : skewAdjoint A, ∫⁻ x, f x ∂l b < ∞)⟩ := h.continuous_and_lt_top hf h_supp
  -- Units are dense, so they can tend to zero.
  have units_neBot : (comap Units.val (𝓝 (0 : A))).NeBot := comap_neBot fun s hs ↦ by
    simpa [Set.Nonempty, IsUnit, and_comm] using
      (dense_of_ae P.ae_isUnit).inter_nhds_nonempty hs
  let cut (y : Aˣ) : Set (skewAdjoint A) := {b | (y * star y).1 * b.1 ∈ O}
  have cover : AECover P.skewMeasure (comap Units.val (𝓝 0)) cut := by
    refine ⟨.of_forall fun b ↦ ?_, fun _ ↦ isOpen_O.measurableSet.preimage (by fun_prop)⟩
    have h_small : Tendsto (fun y : A ↦ y * star y * b.1) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact tendsto_comap.eventually (h_small.eventually (isOpen_O.mem_nhds (zero_mem O)))
  have h_cut (y : Aˣ) :
      ∫ b in cut y, ∫ x, f x * P.ψ (P.element * b.1 * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.1 * t))
          ∂volume ∂P.skewMeasure =
        (P.skewMeasure (cut y) * ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O},
          ∫⁻ x, f x ∂l (b + t) ∂P.skewMeasure).toReal := by
    rw [← h.setLIntegral_slab hf]
    exact setIntegral_eq_slab hJ hψ hf h_supp (by simp [mul_comm])
      (by simp [skewAdjoint.star_val_eq])
  have h_mean : Tendsto (fun y : Aˣ ↦ (P.skewMeasure (cut y) *
      ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.1 * b.1 ∈ O}, ∫⁻ x, f x ∂l (b + t)
        ∂P.skewMeasure).toReal) (comap Units.val (𝓝 0)) (𝓝 (∫⁻ x, f x ∂l t).toReal) :=
    (tendsto_toReal (mass_fin t).ne).comp (tendsto_average_skew mass_cont t)
  -- The cut integrals tend both to the full integral and to the mass of the quadric.
  refine tendsto_nhds_unique (cover.integral_tendsto_of_countably_generated h_int) ?_
  simp only [h_cut]
  exact (Complex.continuous_ofReal.tendsto _).comp h_mean

end Inversion

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.ResidueClasses
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes modulo a lattice at a finite place

Let `A` be a finite place, `R` its ring of integers, `κ` an index type, `L` the lattice `R^κ` of
integral vectors in `A^κ` and `g` a unit of `A`.

* `New.Floors.IntegralPlace.latticeMultiple`, `New.Floors.IntegralPlace.residueClass`: the lattice
  `g L` and its classes. They are compact and, for finite `κ`, open of volume `modulus g ^ card κ`.

Notions from other files:

* `New.Floors.IntegralPlace`: the structure `P` that makes `A` a finite place; `P.integers` is the
  ring of integers `R`, and `P.modulus x` is the inverse of the generalised index of `x R` in `R`.
-/

namespace New.Floors.IntegralPlace

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]

variable (κ) in
/-- The lattice `g L`, where `L = R^κ` is the lattice of vectors with entries in the ring of
integers `R` of the finite place `A`: the vectors `y` with every `g⁻¹ * y i` in `R`. -/
def latticeMultiple (g : Aˣ) : AddSubgroup (κ → A) :=
  .pi univ fun _ : κ ↦ P.integers.toAddSubgroup.comap (AddMonoidHom.mulLeft g⁻¹.val)

/-- A vector lies in the lattice `g L`, `L` the lattice of integral vectors, exactly when all its
entries, divided by `g`, lie in the ring of integers `P.integers` of the place. -/
lemma mem_latticeMultiple {g : Aˣ} {y : κ → A} :
    y ∈ latticeMultiple κ g ↔ ∀ i : κ, g⁻¹.val * y i ∈ P.integers := by
  simp [latticeMultiple, AddSubgroup.mem_pi]

/-- The lattice `g L`, `L = R^κ`, is the product of copies of the set `g R`, where `R` is the ring
of integers of the finite place `A`. -/
lemma coe_latticeMultiple (g : Aˣ) :
    (latticeMultiple κ g : Set (κ → A)) = univ.pi fun _ : κ ↦ {x : A | g⁻¹.val * x ∈ P.integers} :=
  rfl

/-- The lattice `g L`, where `L = R^κ` and `R = P.integers` is the ring of integers of the finite
place `A`, is compact. -/
lemma isCompact_latticeMultiple (g : Aˣ) : IsCompact (latticeMultiple κ g : Set (κ → A)) := by
  have h_factor : IsCompact {x : A | g⁻¹.val * x ∈ P.integers} := by
    change IsCompact ((fun x : A ↦ g⁻¹ • x) ⁻¹' (P.integers : Set A))
    exact (Homeomorph.smul g⁻¹).isCompact_preimage.2 isCompact_O
  rw [coe_latticeMultiple]
  exact isCompact_univ_pi fun _ ↦ h_factor

/-- The class `x₀ + g L` of `x₀` modulo the lattice `g L`, where `L` is the lattice of integral
vectors. -/
def residueClass (g : Aˣ) (x₀ : κ → A) : Set (κ → A) :=
  {x : κ → A | x - x₀ ∈ latticeMultiple κ g}

/-- The class `x₀ + g L` of a vector `x₀` modulo `g L`, `L` the lattice of integral vectors, is
compact. -/
lemma isCompact_residueClass (g : Aˣ) (x₀ : κ → A) : IsCompact (residueClass g x₀) :=
  (Homeomorph.subRight x₀).isCompact_preimage.2 (isCompact_latticeMultiple g)

variable [Fintype κ]

/-- For a finite index type `κ`, the lattice `g L` is open, where `L = R^κ` and `R = P.integers` is
the ring of integers of the finite place `A`. -/
lemma isOpen_latticeMultiple (g : Aˣ) : IsOpen (latticeMultiple κ g : Set (κ → A)) := by
  have h_factor : IsOpen {x : A | g⁻¹.val * x ∈ P.integers} :=
    isOpen_O.preimage (continuous_const_mul _)
  rw [coe_latticeMultiple]
  exact isOpen_set_pi finite_univ fun _ _ ↦ h_factor

/-- For a unit `g` of the finite place `A` and the lattice `L = R^κ` of integral vectors, the
lattice `g L` has volume `modulus g ^ card κ`; here `modulus g` is the volume of `g R`. -/
lemma volume_latticeMultiple (g : Aˣ) :
    volume (latticeMultiple κ g : Set (κ → A)) = P.modulus g ^ card κ := by
  rw [coe_latticeMultiple, volume_pi_pi, volume_setOf_mul_mem, modulus_inv, inv_inv,
    Finset.prod_const, Finset.card_univ]

/-- The class `x₀ + g L` of a vector `x₀` modulo `g L`, `L` the lattice of integral vectors, is
open when the index type is finite. -/
lemma isOpen_residueClass (g : Aˣ) (x₀ : κ → A) : IsOpen (residueClass g x₀) :=
  (isOpen_latticeMultiple g).preimage (continuous_sub_right x₀)

/-- For a unit `g` of the finite place `A` and the lattice `L` of integral vectors, each class
`x₀ + g L` has volume `modulus g ^ card κ`; here `modulus g` is the volume of `g R`. -/
lemma volume_residueClass (g : Aˣ) (x₀ : κ → A) :
    volume (residueClass g x₀) = P.modulus g ^ card κ := by
  rw [← volume_latticeMultiple]
  change volume ((fun x : κ → A ↦ x - x₀) ⁻¹' latticeMultiple κ g) = _
  exact (measurePreserving_sub_right volume x₀).measure_preimage
    (isOpen_latticeMultiple g).measurableSet.nullMeasurableSet

end New.Floors.IntegralPlace
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.ClassGaussSums
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gauss sums of classes modulo a lattice at a finite place

Let `A` be a finite place (`New.Floors.IntegralPlace`) with ring of integers `R`, modulus `modulus`
and a character `ψ` that is trivial on traces. Let `L` be the lattice of integral vectors and `g` a
unit of `A`.

Notions from other files:

* `New.Floors.IntegralPlace`: a semilocal field with conjugation, a compact open subring `R` of
  volume `1` that is self-dual for `ψ`, an integral `τ` with `τ + τ̄ = 1`, a skew unit
  `δ = skewUnit`, a modulus and a measure `skewMeasure` on the skew elements, those with `b̄ = -b`.
* `New.Floors.IntegralPlace.latticeMultiple κ g`: the lattice `g L` in `κ → A`.
* `New.IsUnimodular R J`: the matrix `J` is hermitian and invertible over `R`.
* `New.Floors.Place.IsDisintegration`: the measures `l t`, indexed by skew `t`, disintegrate a
  measure along `x ↦ x* J x`, with `l t` living over the value `δ⁻¹ t`.

Main definition and results:

* `New.Floors.IntegralPlace.classGaussSum`: the Gauss sum of a hermitian form on a class modulo
  `g L`.
* `New.Floors.IntegralPlace.enorm_classGaussSum_sq_le`: Weyl differencing bounds it, for a
  unimodular form, in terms of the denominator of the frequency.
* `New.Floors.IntegralPlace.integral_classGaussSum`,
  `New.Floors.IntegralPlace.measure_residueClass_le_lintegral`: by Fourier inversion, the mass of a
  class on a quadric is the integral of its Gauss sums over the skew frequencies if they are
  integrable, and it is always at most the integral of their modulus.

## Relation to the literature

Known result: bounds for local densities of hermitian forms by Gauss sums, part of Siegel's formula
for representing a number by a hermitian form. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

namespace New.Floors.IntegralPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField _root_.ComplexConjugate
open scoped _root_.GRHReadable.NNReal _root_.NNReal

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- The Gauss sum of the class `x₀ + g L` at the frequency `b`: the integral over the class of
`ψ (τ b (x* J x - α))`, where `τ + τ̄ = 1`. -/
noncomputable def classGaussSum (J : Matrix κ κ A) (g : Aˣ) (x₀ : κ → A) (α b : A) : ℂ :=
  ∫ y : κ → A in latticeMultiple κ g, P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))

/-- If `ψ` is trivial on traces and `b` is skew, then `ψ (τ b (s + s̄)) = ψ (b s)`, where
`τ + τ̄ = 1`. -/
lemma psi_mul_trace (hψ : ∀ x : A, P.ψ (x + star x) = 1) {b : A} (hb : star b = -b) (s : A) :
    P.ψ (P.element * b * (s + star s)) = P.ψ (b * s) := by
  have h_split : P.element * b * (s + star s) =
      b * s + (-(star P.element * b * s) + star (-(star P.element * b * s))) := by
    rw [star_neg, star_mul', star_mul', star_star, hb]
    linear_combination (b * s) * P.element_add_star
  rw [h_split, P.ψ.map_add_eq_mul, hψ, mul_one]

/-- The phase of Weyl differencing. For hermitian `J`, skew `b` and `ψ` trivial on traces, the
quotient of the values of `x ↦ ψ (τ b (x* J x - α))` at `x + d` and `x` is
`ψ (τ b d* J d) ψ (b x* J d)`. -/
lemma conj_psi_mul_psi_add {J : Matrix κ κ A} (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {b : A} (hb : star b = -b) (α : A) (x d : κ → A) :
    conj (P.ψ (P.element * b * (star x ⬝ᵥ J *ᵥ x - α))) *
        P.ψ (P.element * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) =
      P.ψ (P.element * b * (star d ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star x ⬝ᵥ J *ᵥ d)) := by
  classical
  have h_expand : P.element * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α) =
      P.element * b * (star x ⬝ᵥ J *ᵥ x - α) + (P.element * b * (star d ⬝ᵥ J *ᵥ d) +
        P.element * b * (star x ⬝ᵥ J *ᵥ d + star (star x ⬝ᵥ J *ᵥ d))) := by
    rw [star_dotProduct_mulVec_comm hJ, star_add, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add]
    ring
  have h_unit (a : A) : conj (P.ψ a) * P.ψ a = 1 := by simp [Complex.conj_mul', P.norm_psi]
  rw [h_expand, P.ψ.map_add_eq_mul, ← mul_assoc, h_unit, one_mul, P.ψ.map_add_eq_mul,
    psi_mul_trace hψ hb]

section Weyl

variable [DecidableEq κ] {J : Matrix κ κ A}

/-- Duality for a unimodular form `J`: if the character `y ↦ ψ (b y* J d)` is trivial on the lattice
`g L`, where `L` is the lattice of integral vectors, then `b ḡ d` is an integral vector. -/
lemma smul_mem_intVectors_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g : Aˣ} {b : A}
    {d : κ → A} (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    (b * star g.val) • d ∈ intVectors P.integers κ := by
  -- As `J` is invertible over `R`, it suffices that `J (b ḡ d)` is integral. By self-duality of
  -- `R`, test this against `r ∈ R`, using the vector of `g L` with `i`-th entry `g r̄`.
  obtain ⟨-, V, hV, rfl⟩ := hJ
  refine (mulVec_mem_intVectors_iff hV).1 ?_
  intro i
  show (V.val *ᵥ ((b * star g.val) • d)) i ∈ P.integers
  refine (P.self_dual _).1 fun (r : A) (hr : r ∈ P.integers) ↦ ?_
  have h_mem : Pi.single i (g.val * star r) ∈ latticeMultiple κ g := by
    refine mem_latticeMultiple.2 fun j ↦ ?_
    simp [Pi.single_apply, apply_ite (· ∈ P.integers), P.isAdelic.star_mem hr]
  have h_eq : r * (V.val *ᵥ ((b * star g.val) • d)) i =
      b * (star (Pi.single i (g.val * star r) : κ → A) ⬝ᵥ V.val *ᵥ d) := by
    simp [mulVec_smul, mul_assoc, mul_left_comm]
  rw [h_eq]
  exact h_triv _ h_mem
/-- Let `J` be unimodular over the ring of integers `R` and let `w` be a unit such that `w R`
contains every integral `c` for which `g ḡ b c` is integral. If the character `y ↦ ψ (b y* J d)` is
trivial on `g L`, where `L` is the lattice of integral vectors and `d ∈ g L`, then `d ∈ g w L`. -/
lemma mem_latticeMultiple_mul_of_psi_eq_one (hJ : IsUnimodular P.integers J) {g w : Aˣ} {b : A}
    {d : κ → A} (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈
      P.integers)
    (hd : d ∈ latticeMultiple κ g)
    (h_triv : ∀ y ∈ latticeMultiple κ g, P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) = 1) :
    d ∈ latticeMultiple κ (g * w) := by
  refine mem_latticeMultiple.2 fun i ↦ ?_
  have h_mem : (b * star g.val) • d ∈ intVectors P.integers κ :=
    smul_mem_intVectors_of_psi_eq_one hJ h_triv
  have h_eq : (g * star g).val * b * (g⁻¹.val * d i) = b * star g.val * d i := by
    rw [Units.val_mul, Units.coe_star]
    linear_combination (b * star g.val * d i) * g.mul_inv
  have h_int : (g * star g).val * b * (g⁻¹.val * d i) ∈ P.integers := by
    rw [h_eq]
    exact h_mem i
  have h_div : w⁻¹.val * (g⁻¹.val * d i) ∈ P.integers := hw _ (mem_latticeMultiple.1 hd i) h_int
  simpa [mul_assoc] using h_div
/-- Weyl differencing, with the volumes expressed by the modulus `P.modulus`: the lattice `g L` of
vectors has volume `P.modulus g ^ card κ`. Let `J` be unimodular over the ring of integers `R`, `b`
skew and `ψ` trivial on traces. Let `w` be a unit such that `w R` contains every integral `c` for
which `g ḡ b c` is integral. Then the squared modulus of `classGaussSum J g x₀ α b` is at most the
volume of `g L` times the volume of `g w L`, where `L` is the lattice of integral vectors.
`classGaussSum J g x₀ α b` is the integral over the class `x₀ + g L` of `ψ (τ b (x* J x - α))`, with
`τ` the fixed integral element satisfying `τ + τ̄ = 1`. -/
lemma enorm_classGaussSum_sq_le (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    (g : Aˣ) (x₀ : κ → A) (α : A) {b : A} (hb : star b = -b) {w : Aˣ}
    (hw : ∀ c ∈ P.integers, (g * star g).val * b * c ∈ P.integers → w⁻¹.val * c ∈ P.integers) :
    ‖classGaussSum J g x₀ α b‖ₑ ^ 2 ≤
      P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ := by
  -- The square is the integral over `d ∈ M = g L` of the autocorrelation `corr d`. Up to a phase
  -- this is the integral of a character of `M`, which is trivial only for `d ∈ N = g w L`.
  let M : AddSubgroup (κ → A) := latticeMultiple κ g
  let N : Set (κ → A) := latticeMultiple κ (g * w)
  have M_open : IsOpen (M : Set (κ → A)) := isOpen_latticeMultiple g
  have M_compact : IsCompact (M : Set (κ → A)) := isCompact_latticeMultiple g
  let F (y : κ → A) : ℂ := P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))
  have hψ_cont : Continuous P.ψ := P.continuous_psi
  have F_cont : Continuous F := by fun_prop
  let corr (d : κ → A) : ℂ := ∫ y in M, conj (F y) * F (y + d)
  have h_char (d y y' : κ → A) : P.ψ (b * (star (y + y') ⬝ᵥ J *ᵥ d)) =
      P.ψ (b * (star y ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star y' ⬝ᵥ J *ᵥ d)) := by
    rw [star_add, add_dotProduct, mul_add, P.ψ.map_add_eq_mul]
  have h_phase (y d : κ → A) : conj (F y) * F (y + d) =
      P.ψ (P.element * b * (star d ⬝ᵥ J *ᵥ d)) *
        (P.ψ (b * (star x₀ ⬝ᵥ J *ᵥ d)) * P.ψ (b * (star y ⬝ᵥ J *ᵥ d))) := by
    simp only [F, ← add_assoc x₀]
    rw [conj_psi_mul_psi_add hJ.left hψ hb, h_char]
  have h_corr (d : κ → A) (hd : d ∈ M) :
      ‖corr d‖ₑ ≤ N.indicator (fun _ ↦ volume (M : Set (κ → A))) d := by
    simp only [corr, h_phase, integral_const_mul]
    rw [setIntegral_char M_open (χ := fun y : κ → A ↦ P.ψ (b * (star y ⬝ᵥ J *ᵥ d))) (h_char d)]
    split_ifs with h_triv
    · have h_mem : d ∈ N := mem_latticeMultiple_mul_of_psi_eq_one hJ hw hd h_triv
      have h_norm (a : A) : ‖P.ψ a‖ₑ = 1 := by simp [← ofReal_norm, P.norm_psi]
      rw [indicator_of_mem h_mem]
      simpa [h_norm, ← ofReal_norm, Measure.real] using ofReal_toReal_le
    · simp
  have h_sq : conj (∫ y in M, F y) * ∫ y in M, F y = ∫ d in M, corr d := by
    have h_integrable : Integrable (uncurry fun (y d : κ → A) ↦ conj (F y) * F (y + d))
        ((volume.restrict M).prod (volume.restrict M)) := by
      rw [Measure.prod_restrict]
      exact ContinuousOn.integrableOn_compact (M_compact.prod M_compact) (by fun_prop)
    rw [← integral_conj, ← integral_mul_const, ← integral_integral_swap h_integrable]
    refine setIntegral_congr_fun M_open.measurableSet fun y hy ↦ ?_
    rw [integral_const_mul, setIntegral_add_left_eq_self_of_mem F hy]
  calc ‖classGaussSum J g x₀ α b‖ₑ ^ 2
    _ = ‖∫ d in M, corr d‖ₑ := by rw [← h_sq, enorm_mul, RCLike.enorm_conj, sq, classGaussSum]
    _ ≤ ∫⁻ d in M, ‖corr d‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ d in M, N.indicator (fun _ ↦ volume (M : Set (κ → A))) d :=
      setLIntegral_mono' M_open.measurableSet h_corr
    _ ≤ ∫⁻ d, N.indicator (fun _ ↦ volume (M : Set (κ → A))) d := setLIntegral_le_lintegral _ _
    _ = P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ := by
      rw [lintegral_indicator_const (isOpen_latticeMultiple _).measurableSet,
        volume_latticeMultiple, volume_latticeMultiple, Units.val_mul, map_mul]

end Weyl

variable {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- For a unit `g`, a vector `x₀` and `α : A`, the Gauss sums of the class `x₀ + g L` at level `α`
are integrable in the skew frequency `b` for the measure `P.skewMeasure` as soon as their modulus
has a finite integral. -/
lemma integrable_classGaussSum {g : Aˣ} {x₀ : κ → A} {α : A}
    (h_lt : ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure < ∞) :
    Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b) P.skewMeasure := by
  have hψ_cont : Continuous P.ψ := P.continuous_psi
  have h_cont : Continuous (uncurry fun (b : skewAdjoint A) (y : κ → A) ↦
      P.ψ (P.element * b * (star (x₀ + y) ⬝ᵥ J *ᵥ (x₀ + y) - α))) := by
    fun_prop
  have h_meas : AEStronglyMeasurable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b)
      P.skewMeasure := by
    simp only [classGaussSum]
    exact h_cont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  exact ⟨h_meas, h_lt⟩

/-- Fourier inversion for a class. Let the measures `l t` disintegrate Haar measure along the
hermitian form of `J`, and let `ψ` be trivial on traces. If the Gauss sums of the class
`residueClass g x₀ = x₀ + g L` are integrable over the skew frequencies for the measure
`P.skewMeasure`, their integral is the mass of the class on the quadric `x* J x = δ⁻¹ t`, where
`δ = P.skewUnit`. -/
lemma integral_classGaussSum (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b)
      P.skewMeasure) :
    ∫ b : skewAdjoint A, classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b ∂P.skewMeasure =
      (l t (residueClass g x₀)).toReal := by
  classical
  let f : (κ → A) → ℝ≥0 := (residueClass g x₀).indicator 1
  have h_clopen : IsClopen (residueClass g x₀) :=
    ⟨(isCompact_residueClass g x₀).isClosed, isOpen_residueClass g x₀⟩
  have hf : Continuous f := h_clopen.continuous_indicator continuous_one
  have h_supp : HasCompactSupport f :=
    .intro (isCompact_residueClass g x₀) fun x hx ↦ indicator_of_notMem hx 1
  have h_sum (b : skewAdjoint A) :
      ∫ x : κ → A, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t)) =
        classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b := by
    rw [classGaussSum, ← integral_indicator (isOpen_latticeMultiple g).measurableSet,
      ← integral_add_left_eq_self _ x₀]
    refine integral_congr_ae (.of_forall fun y : κ → A ↦ ?_)
    simp [f, residueClass, indicator_apply, apply_ite NNReal.toReal, apply_ite Complex.ofReal]
  have h_mass : ∫⁻ x, f x ∂l t = l t (residueClass g x₀) := by
    rw [← lintegral_indicator_one h_clopen.isOpen.measurableSet]
    simp [f, ENNReal.coe_indicator, Pi.one_def]
  rw [← h_mass]
  simp only [← h_sum] at h_int ⊢
  exact integral_skewMeasure_eq_toReal_lintegral h hJ hψ hf h_supp t h_int

/-- Let the measures `l t` disintegrate Haar measure along the hermitian form of `J`, and let `ψ` be
trivial on traces. The mass of the class `residueClass g x₀ = x₀ + g L` on the quadric
`x* J x = δ⁻¹ t`, where `δ = P.skewUnit`, is at most the integral of the modulus of its Gauss sums
over the skew frequencies, for the measure `P.skewMeasure`. -/
lemma measure_residueClass_le_lintegral (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤
      ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ (P.skewUnit⁻¹.val * t) b‖ₑ ∂P.skewMeasure := by
  classical
  let α : A := P.skewUnit⁻¹.val * t
  obtain h_top | h_lt :=
    eq_top_or_lt_top (∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure)
  · exact le_top.trans h_top.ge
  have h_int : Integrable (fun b : skewAdjoint A ↦ classGaussSum J g x₀ α b) P.skewMeasure :=
    integrable_classGaussSum h_lt
  have : IsFiniteMeasureOnCompacts (l t) := h.isFiniteMeasureOnCompacts t
  have h_fin : l t (residueClass g x₀) ≠ ∞ := (isCompact_residueClass g x₀).measure_ne_top
  calc l t (residueClass g x₀)
    _ = ‖∫ b : skewAdjoint A, classGaussSum J g x₀ α b ∂P.skewMeasure‖ₑ := by
      rw [integral_classGaussSum h hJ hψ g x₀ t h_int]
      simp [← ofReal_norm, h_fin]
    _ ≤ _ := enorm_integral_le_lintegral_enorm _

end New.Floors.IntegralPlace
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.SemilocalDensityBounds
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounds for local densities at finitely many finite places

Let `A` be a finite place in the sense of `New.Floors.IntegralPlace`, which may be a product of
several completions, with ring of integers `R` and modulus `modulus`. Let `L` be the lattice of
integral vectors, let the character `ψ` be trivial on traces, and let `ζ_R(μ) = New.idealZeta R μ`
be at most `2`. No uniformizer is assumed: the Gauss sums are summed over the ideals of `R`.

* `New.Floors.IntegralPlace.measure_residueClass_le_idealZeta`: for a unimodular hermitian form of
  rank at least `2 μ + 1`, a class modulo `g L` has mass at most `ζ_R(μ) (modulus g)⁻¹` times its
  volume on each quadric.
* `New.Floors.IntegralPlace.one_add_enorm_measure_intVectors_sub_one_le`: on an integral quadric the
  mass of `L` differs from `1` by at most `ζ_R(μ) - 1`.

Notions from other files:
* `IntegralPlace A`: the data `integers`, `ψ`, `element`, `skewUnit`, `skewMeasure` and `modulus` of
  the place; `element` has trace `1`, and `skewMeasure` is a measure on the skew elements `b`, those
  with `b̄ = -b`. `skewUnit` is a unit of `A` with integral inverse, and
  `(a, b) ↦ element skewUnit⁻¹ a + b` carries `skewMeasure ⊗ skewMeasure` to Haar measure.
* `IsUnimodular R J`: the matrix `J` is hermitian and lies in `GL_n(R)`.
* `IsDisintegration volume J l`: the measures `l t`, on the quadrics `x* J x = skewUnit⁻¹ t`,
  disintegrate the Haar measure.
* `classGaussSum J g x₀ α b`: the integral of `ψ (element b (x* J x - α))` over the class
  `x₀ + g L`.

## Relation to the literature

Known result: bounds for local densities of hermitian forms by Gauss sums, part of Siegel's formula
for representing a number by a hermitian form. See `Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

namespace New.Floors.IntegralPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {μ : ℕ}

/-- At a finite place `A` with ring of integers `R`, let `u` be a unit of `A`, and let `skewMeasure`
be the measure of the place on the skew `b` (those with `b̄ = -b`). Then the square of the measure
of the set of the skew `b` with `u b ∈ R` is at most `(modulus u)⁻¹`, where `modulus x` is the
factor by which multiplication by `x` scales Haar measure. -/
lemma skewMeasure_setOf_mul_mem_sq_le (u : Aˣ) :
    P.skewMeasure {b : skewAdjoint A | u.val * b.val ∈ P.integers} ^ 2 ≤ (P.modulus u)⁻¹ := by
  -- With `τ = element` and `δ = skewUnit`, the map `(a, b) ↦ τ δ⁻¹ a + b` preserves measure and
  -- sends `S × S` into `u⁻¹ R`.
  let S : Set (skewAdjoint A) := {b : skewAdjoint A | u.val * b.val ∈ P.integers}
  have h_sub : S ×ˢ S ⊆ (fun p : skewAdjoint A × skewAdjoint A ↦
      P.element * P.skewUnit⁻¹ * p.1.val + p.2.val) ⁻¹' {x : A | u.val * x ∈ P.integers} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    -- the goal is membership in the preimage
    change u.val * (P.element * P.skewUnit⁻¹ * a.val + b.val) ∈ P.integers
    rw [mul_add, mul_left_comm]
    exact add_mem (mul_mem (mul_mem P.element_mem P.skewUnit_inv_mem) ha) hb
  calc P.skewMeasure S ^ 2
    _ = (P.skewMeasure.prod P.skewMeasure) (S ×ˢ S) := by rw [Measure.prod_prod, sq]
    _ ≤ volume {x : A | u.val * x ∈ P.integers} :=
      (measure_mono h_sub).trans (P.measurePreserving_split.measure_preimage_le _)
    _ = (P.modulus u)⁻¹ := volume_setOf_mul_mem u

/-- A generator of `R + ν R`. For every `ν` there is a unit `η` of `A` that is congruent to `ν`
modulo the ring of integers `R` and such that `η c` is integral exactly when `c` and `ν c` are. So
`η⁻¹` generates the ideal of the `c ∈ R` with `ν c ∈ R`. -/
lemma exists_unit_sub_mem (ν : A) :
    ∃ η : Aˣ, η.val - ν ∈ P.integers ∧ ∀ c : A,
      η.val * c ∈ P.integers ↔ c ∈ P.integers ∧ ν * c ∈ P.integers := by
  -- Cut `A` by an idempotent `e`. Take `η = ν` on the part of `e`, where `ν⁻¹` is integral, and
  -- `η = 1` on the part of `1 - e`, where `ν` is integral.
  obtain ⟨e, he, h_le⟩ : ∃ e : P.integers, e.val * e = e ∧
      P.integers ∙ (1 : A) ⊔ P.integers ∙ ν ≤ P.integers ∙ (1 - e * (1 - ν)) :=
        P.isAdelic.isValuationPair 1 ν
  have h_dvd : (∃ r : P.integers, r.val * (1 - e * (1 - ν)) = 1) ∧
      ∃ s : P.integers, s.val * (1 - e * (1 - ν)) = ν := by
    simpa [Submodule.mem_span_singleton, Subring.smul_def] using h_le
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := h_dvd
  obtain ⟨η, hη⟩ : IsUnit (1 - e.val * (1 - ν)) := .of_mul_eq_one_right _ hr
  rw [← hη] at hr hs
  have h_sub : η.val - ν ∈ P.integers := by
    have h_eq : η.val - ν = ((1 - e) * (1 - s) : P.integers) := by
      push_cast
      -- from `η = 1 - e (1 - ν)`, `s η = ν` and `e e = e`
      linear_combination (1 - s * (1 - e.val)) * hη + (1 - e.val) * hs - s * (1 - ν) * he
    rw [h_eq]
    exact SetLike.coe_mem _
  refine ⟨η, h_sub, fun c : A ↦ ⟨fun hc ↦ ?_, fun ⟨hc, hνc⟩ ↦ ?_⟩⟩
  · -- Multiply `η c ∈ R` by `r`, where `r η = 1`, and by `s`, where `s η = ν`.
    constructor
    · simpa [← mul_assoc, hr] using mul_mem r.property hc
    · simpa [← mul_assoc, hs] using mul_mem s.property hc
  · -- `η c = (η - ν) c + ν c`
    simpa [sub_mul] using add_mem (mul_mem h_sub hc) hνc

variable [Fintype κ] [DecidableEq κ] {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- Let `ζ_R(μ) ≤ 2`, where `ζ_R(μ) = idealZeta R μ` is the sum of `[R : I] ^ (-μ)` over the ideals
of finite index. Let `J` be unimodular of rank at least `2 μ + 1` and let `ψ` be trivial on traces.
The Gauss sum `classGaussSum J g x₀ α b` is the integral of `ψ (τ b (x* J x - α))` over the class
`x₀ + g L`, where `τ = element` is the place's fixed integral element with `τ + τ̄ = 1` (independent
of `b`) and `L` is the lattice of integral vectors. Over the skew frequencies `b`, its absolute
value has integral at most `ζ_R(μ) (modulus g)⁻¹` times the volume `modulus g ^ card κ` of the
class, where `modulus g` is the factor by which multiplication by `g` scales Haar measure. -/
lemma lintegral_enorm_classGaussSum_le_idealZeta (hJ : IsUnimodular P.integers J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (α : A) :
    ∫⁻ b : skewAdjoint A, ‖classGaussSum J g x₀ α b‖ₑ ∂P.skewMeasure ≤
      idealZeta P.integers μ * ((P.modulus g)⁻¹ * P.modulus g ^ card κ) := by
  -- Sort the `b` by the ideal `I = w R` of the `c ∈ R` with `g ḡ b c ∈ R`. In squares, the Gauss
  -- sum saves `[R : I] ^ card κ`, and the set `S I` of the `b` costs `[R : I] (modulus g)⁻¹ ^ 2`.
  let S (I : Ideal P.integers) : Set (skewAdjoint A) :=
    {b : skewAdjoint A | ∀ c ∈ P.integers.subtype '' I, (g * star g).val * b.val * c ∈ P.integers}
  rw [← setLIntegral_univ]
  refine lintegral_le_idealZeta_mul hμ S (.of_forall fun b _ ↦ ?_)
  show ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧ b ∈ S I ∧
    (I.cardQuot : ℝ≥0∞) ^ μ * (‖classGaussSum J g x₀ α b‖ₑ * P.skewMeasure (S I)) ≤
      (P.modulus g)⁻¹ * P.modulus g ^ card κ
  obtain ⟨w, hw⟩ : ∃ w : Aˣ, ∀ c : A,
      w⁻¹.val * c ∈ P.integers ↔ c ∈ P.integers ∧ (g * star g).val * b.val * c ∈ P.integers := by
    obtain ⟨η, -, hη⟩ : ∃ η : Aˣ, η.val - (g * star g).val * b.val ∈ P.integers ∧
        ∀ c : A, η.val * c ∈ P.integers ↔ c ∈ P.integers ∧ (g * star g).val * b.val * c ∈
          P.integers :=
      exists_unit_sub_mem ((g * star g).val * b.val)
    exact ⟨η⁻¹, by simpa only [inv_inv] using hη⟩
  have h_one_mem : w⁻¹.val * w.val ∈ P.integers := by simp
  have hw_int : w.val ∈ P.integers := ((hw w).1 h_one_mem).left
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      P.integers.subtype '' I = {x : A | w⁻¹.val * x ∈ P.integers} ∧ I.cardQuot = (P.modulus w)⁻¹ :=
    exists_ideal_cardQuot_eq w hw_int
  have hb_mem : b ∈ S I := fun c hc ↦ ((hw c).1 (hI_eq.subset hc)).right
  have h_gauss : ‖classGaussSum J g x₀ α b‖ₑ ^ 2 ≤
      P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ :=
    enorm_classGaussSum_sq_le hJ hψ g x₀ α skewAdjoint.star_val_eq fun c hc hc' ↦
      (hw c).2 ⟨hc, hc'⟩
  have h_set : P.skewMeasure (S I) ^ 2 ≤ (P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹ := by
    have h_sub : S I ⊆ {b' : skewAdjoint A | (g * star g * w).val * b'.val ∈ P.integers} := by
      intro b' hb'
      have hw_mem : w.val ∈ P.integers.subtype '' I := hI_eq.superset (by simp)
      simpa [mul_right_comm] using hb' w hw_mem
    calc P.skewMeasure (S I) ^ 2
      _ ≤ (P.modulus (g * star g * w).val)⁻¹ := by
        grw [measure_mono h_sub, skewMeasure_setOf_mul_mem_sq_le]
      _ = (P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹ := by simp [ENNReal.mul_inv, sq]
  refine ⟨I, hI_ne, hb_mem, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card κ = 2 * μ + 1 + k := Nat.exists_eq_add_of_le h_rank
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hI_card]
  calc ((P.modulus w)⁻¹ ^ μ * (‖classGaussSum J g x₀ α b‖ₑ * P.skewMeasure (S I))) ^ 2
    _ ≤ ((P.modulus w)⁻¹ ^ μ) ^ 2 * (P.modulus g ^ card κ * (P.modulus g * P.modulus w) ^ card κ *
        ((P.modulus g)⁻¹ ^ 2 * (P.modulus w)⁻¹)) := by
      grw [mul_pow, mul_pow, h_gauss, h_set]
    _ = ((P.modulus g)⁻¹ * P.modulus g ^ card κ) ^ 2 *
        (P.modulus w * (P.modulus w)⁻¹) ^ (2 * μ + 1) * P.modulus w ^ k := by
      rw [hk]
      ring
    _ ≤ ((P.modulus g)⁻¹ * P.modulus g ^ card κ) ^ 2 := by
      have hw_mul : P.modulus w * (P.modulus w)⁻¹ ≤ 1 := (P.modulus w).mul_inv_le_one
      have hw_le : P.modulus w ≤ 1 := modulus_le_one w hw_int
      grw [hw_mul, hw_le, one_pow, one_pow, mul_one, mul_one]

/-- The mass of a class `x₀ + g L` on a quadric, for any unit `g`, where `L` is the lattice of
integral vectors and `modulus g` is the factor by which multiplication by `g` scales Haar measure.
Let `ζ_R(μ) ≤ 2`, where `ζ_R(μ) = idealZeta R μ` is the sum of `[R : I] ^ (-μ)` over the ideals of
finite index. Let `J` be unimodular of rank at least `2 μ + 1`, let the measures `l t`, on the
quadrics `x* J x = skewUnit⁻¹ t` for skew `t`, disintegrate Haar measure, and let `ψ` be trivial on
traces. Then the class has mass at most `ζ_R(μ) (modulus g)⁻¹` times its volume for every `l t`. -/
theorem measure_residueClass_le_idealZeta (h : P.IsDisintegration volume J l)
    (hJ : IsUnimodular P.integers J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
      (hμ : idealZeta P.integers μ ≤ 2)
    (h_rank : 2 * μ + 1 ≤ card κ) (g : Aˣ) (x₀ : κ → A) (t : skewAdjoint A) :
    l t (residueClass g x₀) ≤ idealZeta P.integers μ * (P.modulus g)⁻¹ * volume
      (residueClass g x₀) := by
  have hJ_herm : Jᴴ = J := hJ.left
  grw [measure_residueClass_le_lintegral h hJ_herm hψ,
    lintegral_enorm_classGaussSum_le_idealZeta hJ hψ hμ h_rank, volume_residueClass, mul_assoc]

end New.Floors.IntegralPlace
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.StandardQuadrics
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The quadrics of the standard form at a finite place

At a finite place the standard hermitian form of rank at least two has a basis that begins with a
hyperbolic pair. So the volume disintegrates along the form, and the local density bound applies to
the measures of its quadrics.

* `New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis`: the disintegration.
* `New.Floors.IntegralPlace.exists_kernel_isDisintegration_le`: if ψ is trivial on traces,
  ζ_R(μ) ≤ 2 and the rank is at least 2μ + 2, then some s-finite kernel is a disintegration of the
  volume for which the points y of a quadric with u y integral, for a unit u, have bounded mass.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures on the quadrics of a form, continuous
  in the index, whose integral over the index is a given measure.
* `New.Floors.Place.quadricMeasure`: the measure on a quadric of a hyperbolic plane plus a form.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index in R.
* `New.Floors.coordinateBox`: the vectors with all coordinates in a given set.

## Relation to the literature

Known result: a local density bound for hermitian forms. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.Function _root_.Function

section Place

variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Let `B` have as many columns as rows, with Gram matrix `planeSumGram S` for the form `T`: a
hyperbolic plane plus `S`. Let `det T` have modulus one (a matrix scales the volume by the modulus
of its determinant) and let `S` be hermitian with `S * S = 1`, so that the columns of `B` are a
basis. Then `B` carries the measures `P.quadricMeasure S b`, on the quadrics of norm `δ⁻¹ b` for
`planeSumGram S` (`δ = P.skewUnit`), to a disintegration of the volume along `T`: they are the fiber
measures of the volume on the quadrics `x* T x = δ⁻¹ b`. -/
lemma Place.isDisintegration_map_quadricMeasure {T : Matrix ι ι A}
    {S : Matrix κ κ A} {B : Matrix ι (Fin 2 ⊕ κ) A} (h_gram : Bᴴ * T * B = planeSumGram S)
    (h_card : card ι = card (Fin 2 ⊕ κ)) (hT : P.modulus T.det = 1) (hS : Sᴴ = S)
    (hS_sq : S * S = 1) :
    P.IsDisintegration volume T
      fun b : skewAdjoint A ↦ (P.quadricMeasure S b).map (B *ᵥ ·) := by
  have h_plane : planeSumGram S * planeSumGram S = 1 := by
    simp [fromBlocks_multiply, hS_sq, ← one_fin_two]
  -- Reindex the columns of `B` to get a square matrix `M`. Its Gram matrix has square one.
  let e : ι ≃ Fin 2 ⊕ κ := equivOfCardEq h_card
  let M : Matrix ι ι A := B * inclMatrix A e
  have gram_sq : (Mᴴ * T * M) ^ 2 = 1 := by
    rw [gram_mul, h_gram, gram_inclMatrix, sq, submatrix_mul_equiv, h_plane, submatrix_one_equiv]
  have h_unit : IsUnit M.det := by
    rw [sq, ← mul_assoc] at gram_sq
    exact isUnit_det_of_left_inverse gram_sq
  -- Taking determinants, `modulus M.det ^ 4 = 1`; so `B` keeps the volume.
  have h_mod : P.modulus M.det = 1 := by
    have h_star : P.modulus (star M.det) = P.modulus M.det := (P.modulus_star_and_neg M.det).left
    have h_pow : P.modulus M.det ^ 4 = 1 :=
      calc
        P.modulus M.det ^ 4 = (P.modulus (star M.det) * P.modulus T.det * P.modulus M.det) ^ 2 := by
          rw [h_star, hT]
          ring
        _ = P.modulus ((Mᴴ * T * M) ^ 2).det := by
          simp only [det_pow, det_mul, det_conjTranspose, map_pow, map_mul]
        _ = 1 := by rw [gram_sq, det_one, map_one]
    exact (ENNReal.pow_right_strictMono four_ne_zero).injective (h_pow.trans (one_pow 4).symm)
  have h_vol : volume.map (B *ᵥ ·) = volume :=
    calc
      volume.map (B *ᵥ ·) = (volume.map (inclMatrix A e *ᵥ ·)).map (B *ᵥ ·) := by
        rw [(measurePreserving_inclMatrix e).map_eq]
      _ = volume.map (M *ᵥ ·) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        simp only [M, comp_def, mulVec_mulVec]
      _ = volume := by rw [P.map_mulVec_volume ι M h_unit, h_mod, inv_one, one_smul]
  have h_left : planeSumGram S * (Bᴴ * T) * B = 1 := by
    rw [Matrix.mul_assoc, h_gram, h_plane]
  rw [← h_vol]
  exact (isDisintegration_quadricMeasure hS).map h_gram h_left

end Place

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- A finite type with at least two elements has the cardinality of a pair plus a rest. -/
lemma card_eq_card_pair_sum (h : 2 ≤ card κ) : card κ = card (Fin 2 ⊕ Fin (card κ - 2)) := by
  rw [card_sum, card_fin, card_fin, Nat.add_sub_cancel' h]

/-- At a finite place, the standard hermitian form of rank at least two has a basis that begins
with a hyperbolic pair and ends with orthonormal vectors: its Gram matrix is `planeSumGram 1`. -/
lemma IntegralPlace.exists_hyperbolic_basis (h : 2 ≤ card κ) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 := by
  -- With `c̄ c = -1` and `τ + τ̄ = 1`, two orthonormal vectors `x`, `y` give the hyperbolic pair
  -- `x + c y`, `τ̄ x - τ c y`.
  obtain ⟨c, -, hc⟩ : ∃ c : A, c ∈ P.integers ∧ star c * c = -1 := P.isAdelic.exists_norm_neg_one
  have hτ : P.element + star P.element = 1 := P.element_add_star
  let e : κ ≃ Fin 2 ⊕ Fin (card κ - 2) := equivOfCardEq (card_eq_card_pair_sum h)
  let C : Matrix (Fin 2) (Fin 2) A := !![1, star P.element; c, -(P.element * c)]
  have hC : Cᴴ * C = !![0, 1; 1, 0] :=
    calc
      Cᴴ * C = !![1 + star c * c, star P.element - P.element * (star c * c);
          P.element - star P.element * (star c * c),
            P.element * star P.element + P.element * star P.element * (star c * c)] := by
        simp [C, ← ext_iff, mul_apply, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
      _ = !![0, 1; 1, 0] := by simp [hc, hτ, add_comm (star P.element)]
  -- The basis is `C` on the first two vectors and the identity on the rest.
  let D : Matrix (Fin 2 ⊕ Fin (card κ - 2)) (Fin 2 ⊕ Fin (card κ - 2)) A := fromBlocks C 0 0 1
  have hD : Dᴴ * D = planeSumGram 1 := by
    simp [D, fromBlocks_conjTranspose, fromBlocks_multiply, hC]
  refine ⟨D.submatrix e id, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hD, submatrix_id_id]

variable [DecidableEq κ]

/-- Let `A` be a finite place and let `κ` have at least two elements. Let `B` be a basis for the
standard form on `κ → A` with Gram matrix `planeSumGram 1`: a hyperbolic pair, then orthonormal
vectors. It carries the measures `P.quadricMeasure 1 b`, for skew `b`, on the quadrics of norm
`δ⁻¹ b` for `planeSumGram 1` (`δ = P.skewUnit`), to a disintegration of the volume along
`x ↦ x* x`: they are its fiber measures on the quadrics `x* x = δ⁻¹ b`. -/
lemma IntegralPlace.isDisintegration_of_hyperbolic_basis (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    P.IsDisintegration volume (1 : Matrix κ κ A)
      fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  have h_gram : Bᴴ * (1 : Matrix κ κ A) * B = planeSumGram 1 := by rw [Matrix.mul_one, hB]
  have h_det : P.modulus (1 : Matrix κ κ A).det = 1 := by simp
  isDisintegration_map_quadricMeasure h_gram (card_eq_card_pair_sum h_rank) h_det
    conjTranspose_one (mul_one 1)

/-- Let A be a finite place whose additive character ψ is trivial on traces x + x̄, let ζ_R(μ) ≤ 2,
and let κ have r + 1 ≥ 2μ + 2 elements. Then the volume of A^κ disintegrates along the standard
form x ↦ x* x into an s-finite kernel l, with l β on the quadric x* x = δ⁻¹ β for skew β, and for a
unit u the set `coordinateBox` of the points y with all u y_i in R has mass at most ζ_R(μ) |u|^(-r)
for each l β. Here R is the ring of integers of A, δ = `skewUnit`, ζ_R(μ) = `idealZeta R μ` is the
sum of [R : I]^(-μ) over the ideals I of finite index, and |x| = `modulus x` is the factor by which
multiplication by x scales the volume of A. -/
theorem IntegralPlace.exists_kernel_isDisintegration_le {μ r : ℕ}
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) (hμ : idealZeta P.integers μ ≤ 2) (h_card : card κ = r + 1)
    (h_rank : 2 * μ + 1 ≤ r) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration volume (1 : Matrix κ κ A) l ∧
      ∀ (β : skewAdjoint A) (u : Aˣ), l β (coordinateBox κ {x : A | u.val * x ∈ P.integers}) ≤
        idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by
  have h_two : 2 ≤ card κ := by lia
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_two
  -- The kernel is the image of the measure of the parameters under the flat chart, followed by B.
  obtain ⟨l, h_sfinite, hl⟩ := exists_kernel_eq_map (volume.prod P.skewMeasure)
    (K := fun q : skewAdjoint A × (A × (Fin (card κ - 2) → A)) × skewAdjoint A ↦
      B *ᵥ flatChart 1 q.1 q.2) (by fun_prop)
  have h_dis : P.IsDisintegration volume (1 : Matrix κ κ A) l := by
    have h_eq : (l : skewAdjoint A → Measure (κ → A)) =
        fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) := by
      ext1 b
      rw [hl, Measure.map_map (by fun_prop) (by fun_prop), comp_def]
    rw [h_eq]
    exact P.isDisintegration_of_hyperbolic_basis h_two hB
  refine ⟨l, h_sfinite, h_dis, fun β u ↦ ?_⟩
  -- These points are the class of 0 modulo u⁻¹, of volume |u|^(-(r+1)).
  have h_class : coordinateBox κ {x : A | u.val * x ∈ P.integers} = residueClass u⁻¹ 0 := by
    simp [Set.ext_iff, residueClass, mem_latticeMultiple]
  have h_one : IsUnimodular P.integers (1 : Matrix κ κ A) :=
    ⟨conjTranspose_one, 1, one_mem _, Units.val_one⟩
  have h_cancel : P.modulus u * (P.modulus u)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  calc
    l β (coordinateBox κ {x : A | u.val * x ∈ P.integers}) = l β (residueClass u⁻¹ 0) := by
      rw [h_class]
    _ ≤ idealZeta P.integers μ * (P.modulus ↑u⁻¹)⁻¹ * volume (residueClass u⁻¹ (0 : κ → A)) :=
      measure_residueClass_le_idealZeta h_dis h_one hψ hμ (by lia) u⁻¹ 0 β
    _ = idealZeta P.integers μ * (P.modulus u * (P.modulus u)⁻¹) * (P.modulus u)⁻¹ ^ r := by
      rw [volume_residueClass, h_card, modulus_inv, inv_inv, pow_succ']
      ring
    _ = idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by rw [h_cancel, mul_one]

end New.Floors
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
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

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- For `g` in the adelic unitary group, the inner product `dataInner` of ω(g) vac with its
translate ϱ(y) ω(g) vac is `vacuumFn` evaluated at the adelic vector g⁻¹y. `vacuumFn` is the adelic
vacuum function: for x it is exp(−π ∑_{i,τ} Im(τȷ)|x_{i,τ}|²) · ψ_f(½c₀ȷ x_f*x_f) when the finite
part x_f lies in αÔ^n, and 0 otherwise. -/
lemma dataInner_omega_vacElem_rho :
    V.dataInner (V.ω g V.vacElem) (V.ϱ y (V.ω g V.vacElem)) = vacuumFn (g⁻¹.adeleMatrix *ᵥ y) := by
  have h_move : V.ϱ y (V.ω g V.vacElem) = V.ω g (V.ϱ (g⁻¹.adeleMatrix *ᵥ y) V.vacElem) := by
    rw [omega_rho, mulVec_mulVec, ← G.adeleMatrix_mul, mul_inv_cancel, G.adeleMatrix_one,
      one_mulVec]
  rw [h_move, dataInner_omega, dataInner_vacElem_rho_vacElem]

end New.Space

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
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.MinorSecondOrder
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One minor of a product of three exponentials, to second order

For an orthogonal projection `Q` and small matrices `A₁`, `A₂`, `A₃` we expand
`log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` to second order. The rest vanishes to order three in
the `Aᵢ` and to order two in their parts that cross `Q`; Schwarz's lemma turns this into the bound
`O(δ ζ²)`, where `δ` bounds the `Aᵢ` and `ζ` bounds the commutators `⁅Q, Aᵢ⁆`. All norms are
Hilbert–Schmidt (Frobenius) norms, and no constant depends on the dimension.

The main result is `exists_det_one_add_proj_mul_eq_exp`. The order three is obtained by direct
estimates of the exponential series and of the integral that defines the logarithm. The rest
`logMinorRemainder` is a principal logarithm, holomorphic in the factor `τ` that scales the crossing
parts, and Schwarz's lemma is applied in `τ`.

Notions from other files:
* `logOneAdd M = ∫ s in 0..1, (1 + s M)⁻¹ M` is the matrix logarithm `log (1 + M)`, used for
  `‖M‖ ≤ 1 / 2`.
* `IsStarProjection Q` says that `Q` is an orthogonal projection: self-adjoint and idempotent.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.Complex

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {Q A A₁ A₂ A₃ L L' M S S' Y Y' : Matrix n n ℂ}
  {δ ζ ρ ρ' : ℝ}

/-! ### Expansion of a determinant to second order -/

/-- For a matrix `A` of Frobenius norm at most `1 / 2`, the exponential series after its terms of
order at most two is `A` times a matrix `R` of norm at most `‖A‖ ^ 2`. -/
lemma exists_exp_eq_add_mul (hA : ‖A‖ ≤ 1 / 2) :
    ∃ R : Matrix n n ℂ, NormedSpace.exp A = 1 + A + (2 : ℂ)⁻¹ • (A * A) + A * R ∧
      ‖R‖ ≤ ‖A‖ ^ 2 := by
  let term (k : ℕ) : Matrix n n ℂ := ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 2)
  have h_geometric : HasSum (fun k : ℕ ↦ ‖A‖ ^ 2 / 2 / 2 ^ k) (‖A‖ ^ 2) := hasSum_geometric_two' _
  have h_term (k : ℕ) : ‖term k‖ ≤ ‖A‖ ^ 2 / 2 / 2 ^ k :=
    calc ‖term k‖ ≤ 2⁻¹ * (‖A‖ ^ k * ‖A‖ ^ 2) := by
          rw [norm_smul, norm_inv, norm_natCast, ← pow_add]
          gcongr
          · exact_mod_cast Nat.factorial_le (show 2 ≤ k + 3 by omega)
          · exact norm_pow_le' A (by omega)
      _ ≤ 2⁻¹ * ((1 / 2) ^ k * ‖A‖ ^ 2) := by gcongr
      _ = ‖A‖ ^ 2 / 2 / 2 ^ k := by
          rw [_root_.one_div_pow]
          ring
  have h_summable : Summable term := .of_norm_bounded h_geometric.summable h_term
  refine ⟨∑' k, term k, ?_, tsum_of_norm_bounded h_geometric h_term⟩
  have h_tail : HasSum (fun k : ℕ ↦ ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 3))
      (A * ∑' k, term k) := by
    simpa only [term, mul_smul_comm, ← pow_succ'] using h_summable.hasSum.mul_left A
  have h_tail_exp : HasSum (fun k : ℕ ↦ ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 3))
      (NormedSpace.exp A - ∑ k ∈ Finset.range 3, (k.factorial : ℂ)⁻¹ • A ^ k) :=
    (hasSum_nat_add_iff' 3).2 (NormedSpace.exp_series_hasSum_exp' A)
  rw [← h_tail_exp.unique h_tail]
  simp [Finset.sum_range_succ, pow_two]

/-- For `‖M‖ ≤ 1 / 2` in Frobenius norm and `0 ≤ s ≤ 1`, the trace of `(1 + s M)⁻¹ M` is
`tr M - s tr M²` up to an error of at most `2 ‖M‖³`. -/
lemma norm_trace_inv_one_add_smul_mul_sub_le (hM : ‖M‖ ≤ 2⁻¹) {s : ℝ} (hs_nonneg : 0 ≤ s)
    (hs_le : s ≤ 1) :
    ‖((1 + s • M)⁻¹ * M).trace - (M.trace - s * (M * M).trace)‖ ≤ 2 * ‖M‖ ^ 3 := by
  -- With `V = (1 + s M)⁻¹` we have `V M = M - s M² + s² M² V M`.
  have h_smul : ‖s • M‖ ≤ ‖M‖ := norm_smul_le_of_le_one s le_rfl ⟨hs_nonneg, hs_le⟩
  set V : Matrix n n ℂ := (1 + s • M)⁻¹
  have h_small : ‖s • M‖ ≤ 2⁻¹ := h_smul.trans hM
  have h_near : ‖V - 1‖ ≤ 1 := by linarith [norm_inv_one_add_sub_one_le h_small]
  have h_expand : V * M - (M - s • M * M) = s • M * (s • M) * (V * M) := by
    have h_mul : (1 + s • M) * V = 1 := one_add_mul_inv_one_add (h_small.trans_lt two_inv_lt_one)
    generalize s • M = N at h_mul ⊢
    linear_combination (norm := noncomm_ring) (1 - N) * h_mul * M
  have hVM : ‖V * M‖ ≤ 2 * ‖M‖ :=
    calc ‖V * M‖ = ‖M + (V - 1) * M‖ := by rw [sub_one_mul, add_sub_cancel]
      _ ≤ 2 * ‖M‖ := by grw [norm_add_le, norm_mul_le, h_near, one_mul, two_mul]
  calc ‖(V * M).trace - (M.trace - s * (M * M).trace)‖
      = ‖(s • M * (s • M) * (V * M)).trace‖ := by
        rw [← h_expand, trace_sub, trace_sub, smul_mul_assoc, trace_smul, real_smul]
    _ ≤ ‖M‖ * ‖M‖ * (2 * ‖M‖) := norm_trace_mul_le (norm_mul_le_of_le h_smul h_smul) hVM
    _ = 2 * ‖M‖ ^ 3 := by ring

/-- For a matrix `M` of Frobenius norm at most `1 / 2`, the trace of the matrix logarithm
`logOneAdd M = log (1 + M)` is `tr M - tr M² / 2` up to an error of at most `2 ‖M‖³`. -/
lemma norm_trace_logOneAdd_sub_le (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(logOneAdd M).trace - (M.trace - (M * M).trace / 2)‖ ≤ 2 * ‖M‖ ^ 3 := by
  -- Integrate the expansion of `tr ((1 + s M)⁻¹ M)` over `0 ≤ s ≤ 1`.
  have h_int : IntervalIntegrable (fun s : ℝ ↦ ((1 + s • M)⁻¹ * M).trace)
      MeasureTheory.volume 0 1 := by
    simpa only [one_mul] using intervalIntegrable_trace_mul_inv_one_add_smul_mul hM 1
  have h_log : ∫ s : ℝ in 0..1, ((1 + s • M)⁻¹ * M).trace = (logOneAdd M).trace := by
    simpa only [one_mul] using integral_trace_mul_inv_one_add_smul_mul hM 1
  have h_main : ∫ s : ℝ in 0..1, (M.trace - s * (M * M).trace) = M.trace - (M * M).trace / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    simp [div_eq_inv_mul]
  calc ‖(logOneAdd M).trace - (M.trace - (M * M).trace / 2)‖
      = ‖∫ s : ℝ in 0..1, (((1 + s • M)⁻¹ * M).trace - (M.trace - s * (M * M).trace))‖ := by
        rw [intervalIntegral.integral_sub h_int (Continuous.intervalIntegrable (by fun_prop) 0 1),
          h_log, h_main]
    _ ≤ 2 * ‖M‖ ^ 3 * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact norm_trace_inv_one_add_smul_mul_sub_le hM hs.1.le hs.2
    _ = 2 * ‖M‖ ^ 3 := by simp

/-- `IsExpansion Q Y L S ρ` says that `Y = L + S + ⋯` is an expansion in a small quantity `ρ`:
the term `L` is of first order, `Y - L` is of second order, and the rest `Y - L - S` is of third
order when measured by the trace against `Q`, which keeps the bound free of the dimension. -/
structure IsExpansion (Q Y L S : Matrix n n ℂ) (ρ : ℝ) : Prop where
  /-- The term `L` is of first order. -/
  norm_linear_le : ‖L‖ ≤ ρ
  /-- The difference `Y - L` is of second order. -/
  norm_sub_linear_le : ‖Y - L‖ ≤ ρ ^ 2
  /-- The trace of `Q` times the rest is of third order. -/
  norm_trace_rest_le : ‖(Q * (Y - L - S)).trace‖ ≤ ρ ^ 3

lemma IsExpansion.nonneg (h : IsExpansion Q Y L S ρ) : 0 ≤ ρ :=
  (norm_nonneg L).trans h.norm_linear_le

/-- If `Y = L + S + ⋯` is an expansion in `ρ ≤ 1 / 3`, so that `‖L‖ ≤ ρ` and `‖Y - L‖ ≤ ρ ^ 2`,
then `‖Y‖ ≤ 4 ρ / 3`. -/
lemma IsExpansion.norm_le (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) : ‖Y‖ ≤ 4 / 3 * ρ :=
  calc ‖Y‖ ≤ ‖L‖ + ‖Y - L‖ := norm_le_norm_add_norm_sub' Y L
    _ ≤ ρ + ρ ^ 2 := add_le_add h.norm_linear_le h.norm_sub_linear_le
    _ ≤ 4 / 3 * ρ := by nlinarith [h.nonneg]

/-- For an orthogonal projection `Q` and `‖A‖ ≤ ρ ≤ 1 / 2` in Frobenius norm, the series
`exp A - 1 = A + A² / 2 + ⋯` is an expansion in `ρ`: `‖A‖ ≤ ρ`, `‖exp A - 1 - A‖ ≤ ρ ^ 2`, and the
trace of `Q` times the rest `exp A - 1 - A - A² / 2` has norm at most `ρ ^ 3`. -/
lemma isExpansion_exp (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    IsExpansion Q (NormedSpace.exp A - 1) A ((2 : ℂ)⁻¹ • (A * A)) ρ := by
  obtain ⟨R, h_exp, hR_norm⟩ := exists_exp_eq_add_mul (hA.trans hρ)
  have hR : ‖R‖ ≤ ρ ^ 2 := hR_norm.trans (by gcongr)
  have h_rest : NormedSpace.exp A - 1 - A - (2 : ℂ)⁻¹ • (A * A) = A * R := by
    linear_combination (norm := abel) h_exp
  refine ⟨hA, ?_, ?_⟩
  · calc ‖NormedSpace.exp A - 1 - A‖ = ‖(2 : ℂ)⁻¹ • (A * A) + A * R‖ := by
          rw [← h_rest, add_sub_cancel]
      _ ≤ 2⁻¹ * (ρ * ρ) + 1 / 2 * ρ ^ 2 := by
          grw [norm_add_le, norm_smul, norm_mul_le_of_le hA hA, norm_mul_le_of_le (hA.trans hρ) hR]
          simp
      _ = ρ ^ 2 := by ring
  · calc ‖(Q * (NormedSpace.exp A - 1 - A - (2 : ℂ)⁻¹ • (A * A))).trace‖
        = ‖(Q * A * R).trace‖ := by rw [h_rest, mul_assoc]
      _ ≤ ρ * ρ ^ 2 := norm_trace_mul_le (norm_proj_mul_le hQ hA) hR
      _ = ρ ^ 3 := by ring

/-- Expansions multiply. Let `Q` be an orthogonal projection. Let `Y - 1 = L + S + ⋯` be an
expansion in `ρ ≤ 1 / 3`, that is, `‖L‖ ≤ ρ`, `‖Y - 1 - L‖ ≤ ρ²` and
`‖tr Q (Y - 1 - L - S)‖ ≤ ρ³`, and let `Y' - 1 = L' + S' + ⋯` be one in `ρ' ≤ 1 / 3`. Then
`Y Y' - 1 = (L + L') + (S + S' + L L') + ⋯` is an expansion in `ρ + ρ'`. -/
lemma IsExpansion.mul (hQ : IsStarProjection Q) (h : IsExpansion Q (Y - 1) L S ρ)
    (h' : IsExpansion Q (Y' - 1) L' S' ρ') (hρ : ρ ≤ 1 / 3) (hρ' : ρ' ≤ 1 / 3) :
    IsExpansion Q (Y * Y' - 1) (L + L') (S + S' + L * L') (ρ + ρ') := by
  have h_second : Y * Y' - 1 - (L + L') = (Y - 1 - L) + (Y' - 1 - L') + (Y - 1) * (Y' - 1) := by
    noncomm_ring
  have h_third : Q * (Y * Y' - 1 - (L + L') - (S + S' + L * L')) =
      Q * (Y - 1 - L - S) + Q * (Y' - 1 - L' - S') +
        Q * (Y - 1 - L) * (Y' - 1) + Q * L * (Y' - 1 - L') := by
    noncomm_ring
  refine ⟨norm_add_le_of_le h.norm_linear_le h'.norm_linear_le, ?_, ?_⟩
  · calc ‖Y * Y' - 1 - (L + L')‖ ≤ ρ ^ 2 + ρ' ^ 2 + 4 / 3 * ρ * (4 / 3 * ρ') := by
          grw [h_second, norm_add₃_le, h.norm_sub_linear_le, h'.norm_sub_linear_le,
            norm_mul_le_of_le (h.norm_le hρ) (h'.norm_le hρ')]
      _ ≤ (ρ + ρ') ^ 2 := by nlinarith [mul_nonneg h.nonneg h'.nonneg]
  · calc ‖(Q * (Y * Y' - 1 - (L + L') - (S + S' + L * L'))).trace‖
        ≤ ρ ^ 3 + ρ' ^ 3 + ρ ^ 2 * (4 / 3 * ρ') + ρ * ρ' ^ 2 := by
          grw [h_third, trace_add, trace_add, trace_add, norm_add_le, norm_add₃_le,
            h.norm_trace_rest_le, h'.norm_trace_rest_le,
            norm_trace_mul_le (norm_proj_mul_le hQ h.norm_sub_linear_le) (h'.norm_le hρ'),
            norm_trace_mul_le (norm_proj_mul_le hQ h.norm_linear_le) h'.norm_sub_linear_le]
      _ ≤ (ρ + ρ') ^ 3 := by
          nlinarith [mul_nonneg (sq_nonneg ρ) h'.nonneg, mul_nonneg h.nonneg (sq_nonneg ρ')]

/-- The trace of `Q A (1 - Q) B`. For a projection `Q` it involves only the blocks of `A` and `B`
that cross `Q`, that is, that map the range of `Q` to its kernel or the kernel to the range. -/
def crossTrace (Q A B : Matrix n n ℂ) : ℂ := (Q * A * (1 - Q) * B).trace

/-- The crossing trace `tr Q A (1 - Q) B` is `tr Q A B - tr Q A Q B`. -/
lemma crossTrace_eq_trace_sub_trace (Q A B : Matrix n n ℂ) :
    crossTrace Q A B = (Q * (A * B)).trace - (Q * A * (Q * B)).trace := by
  simp [crossTrace, mul_sub, sub_mul, mul_assoc]

/-- The sum of the crossing traces `crossTrace Q Aᵢ Aⱼ = tr Q Aᵢ (1 - Q) Aⱼ` over `i ≤ j`, with the
terms `i = j` halved: `∑ᵢ tr Q Aᵢ (1 - Q) Aᵢ / 2 + ∑_{i < j} tr Q Aᵢ (1 - Q) Aⱼ`. -/
def crossTraceSum (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (crossTrace Q A₁ A₁ + crossTrace Q A₂ A₂ + crossTrace Q A₃ A₃) / 2 +
    crossTrace Q A₁ A₂ + crossTrace Q A₁ A₃ + crossTrace Q A₂ A₃

/-- The determinant `det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`. For an orthogonal projection `Q` it
is the principal minor of `exp A₁ exp A₂ exp A₃` on the range of `Q`. -/
def expMinor (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det

/-- The terms of first and second order in `log (expMinor Q A₁ A₂ A₃)`, namely
`∑ᵢ tr Q Aᵢ + ∑ᵢ tr Q Aᵢ (1 - Q) Aᵢ / 2 + ∑_{i < j} tr Q Aᵢ (1 - Q) Aⱼ`. -/
def logMinorQuadratic (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃

/-- The principal logarithm of the quotient of the minor `expMinor Q A₁ A₂ A₃` by the exponential
of the main terms `logMinorQuadratic Q A₁ A₂ A₃`. For small `Aᵢ` it is the sum of the terms of order
three and more in `log (expMinor Q A₁ A₂ A₃)`. -/
def logMinorRemainder (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  log (expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃))

/-- If `Q` is idempotent and commutes with `A`, then `1 + Q (exp A - 1) = exp (Q A)`. -/
lemma one_add_mul_exp_sub_one (hQ : IsIdempotentElem Q) (hA : Commute Q A) :
    1 + Q * (NormedSpace.exp A - 1) = NormedSpace.exp (Q * A) := by
  -- On the range of `Q` the matrix `Q A` acts as `A`, and on its kernel as `0`.
  have h_range : SemiconjBy Q (Q * A) A := by rw [SemiconjBy, ← mul_assoc, hQ.eq, hA.eq]
  have h_kernel : SemiconjBy (1 - Q) (Q * A) 0 := by
    rw [SemiconjBy, ← mul_assoc, hQ.one_sub_mul_self, zero_mul, zero_mul]
  have h_exp_range : Q * NormedSpace.exp (Q * A) = NormedSpace.exp A * Q := h_range.exp_right.eq
  have h_exp_kernel : (1 - Q) * NormedSpace.exp (Q * A) = NormedSpace.exp 0 * (1 - Q) :=
    h_kernel.exp_right.eq
  rw [NormedSpace.exp_zero] at h_exp_kernel
  linear_combination (norm := noncomm_ring) hA.exp_right.eq - h_exp_range - h_exp_kernel

/-- The rest `logMinorRemainder`, the logarithm of the quotient of
`det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` by the exponential of the traces `logMinorQuadratic` of
first and second order, does not change when the `Aᵢ` are conjugated by an involution `U` that
commutes with `Q`. -/
lemma logMinorRemainder_conj {U : Matrix n n ℂ} (hU : U * U = 1) (hUQ : Commute U Q) :
    logMinorRemainder Q (U * A₁ * U) (U * A₂ * U) (U * A₃ * U) = logMinorRemainder Q A₁ A₂ A₃ := by
  have hQ : U * Q * U = Q := by rw [hUQ.eq, mul_assoc, hU, mul_one]
  have h_mul (X Y : Matrix n n ℂ) : U * X * U * (U * Y * U) = U * (X * Y) * U := by
    linear_combination (norm := noncomm_ring) U * X * hU * Y * U
  have h_exp (X : Matrix n n ℂ) : NormedSpace.exp (U * X * U) = U * NormedSpace.exp X * U := by
    have h_semiconj : SemiconjBy U X (U * X * U) := by
      rw [SemiconjBy, mul_assoc (U * X), hU, mul_one]
    have h_exp_semiconj : U * NormedSpace.exp X = NormedSpace.exp (U * X * U) * U :=
      h_semiconj.exp_right.eq
    rw [h_exp_semiconj, mul_assoc _ U U, hU, mul_one]
  have h_det (X : Matrix n n ℂ) : (1 + Q * (U * X * U - 1)).det = (1 + Q * (X - 1)).det := by
    have h_conj : 1 + Q * (U * X * U - 1) = U * (1 + Q * (X - 1)) * U := by
      linear_combination (norm := noncomm_ring) hQ - hU - hUQ.eq * X * U
    rw [h_conj, det_mul_comm, ← mul_assoc, hU, one_mul]
  have h_trace (X : Matrix n n ℂ) : (Q * (U * X * U)).trace = (Q * X).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hQ]
  have h_cross (X Y : Matrix n n ℂ) : crossTrace Q (U * X * U) (U * Y * U) = crossTrace Q X Y := by
    have h_conj : Q * (U * X * U) * (1 - Q) * (U * Y * U) = Q * (U * (X * (1 - Q) * Y) * U) := by
      linear_combination (norm := noncomm_ring) Q * U * X * (hU - hQ) * Y * U
    rw [crossTrace, h_conj, h_trace, crossTrace, mul_assoc Q, mul_assoc Q]
  -- Hence neither the minor nor its main terms change.
  simp only [logMinorRemainder, expMinor, logMinorQuadratic, crossTraceSum, h_exp, h_mul, h_det,
    h_cross, mul_add Q, trace_add, h_trace]

/-! ### Scaling the crossing parts -/

/-- The crossing part `Q A (1 - Q) + (1 - Q) A Q` of `A`: for a projection `Q`, the two off-diagonal
blocks of `A` with respect to the range and the kernel of `Q`. -/
def crossPart (Q A : Matrix n n ℂ) : Matrix n n ℂ := Q * A * (1 - Q) + (1 - Q) * A * Q

/-- The matrix `A` with its crossing part `Q A (1 - Q) + (1 - Q) A Q` multiplied by `τ`. -/
def scaleCross (Q A : Matrix n n ℂ) (τ : ℂ) : Matrix n n ℂ :=
  A - crossPart Q A + τ • crossPart Q A

lemma scaleCross_one : scaleCross Q A 1 = A := by simp [scaleCross]

/-- For an idempotent `Q`, the matrix `scaleCross Q A 0`, that is `A` without its crossing part
`Q A (1 - Q) + (1 - Q) A Q`, commutes with `Q`. -/
lemma commute_scaleCross_zero (hQ : IsIdempotentElem Q) : Commute Q (scaleCross Q A 0) := by
  have h_blocks : scaleCross Q A 0 = Q * A * Q + (1 - Q) * A * (1 - Q) := by
    rw [scaleCross, zero_smul, add_zero, crossPart]
    noncomm_ring
  rw [h_blocks]
  calc Q * (Q * A * Q + (1 - Q) * A * (1 - Q))
      = Q * A * Q := by simp [mul_add, ← mul_assoc, hQ.eq, hQ.mul_one_sub_self]
    _ = (Q * A * Q + (1 - Q) * A * (1 - Q)) * Q := by
        simp [add_mul, mul_assoc, hQ.eq, hQ.one_sub_mul_self]

/-- For an idempotent `Q`, conjugation by the involution `2 Q - 1` changes the sign of the factor
`τ` by which `scaleCross Q A τ` multiplies the crossing part `Q A (1 - Q) + (1 - Q) A Q` of the
matrix `A`. -/
lemma scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    scaleCross Q A (-τ) = (2 * Q - 1) * scaleCross Q A τ * (2 * Q - 1) := by
  -- The involution is `1` on the range of `Q` and `-1` on its kernel.
  have h_left : (2 * Q - 1) * Q = Q := by
    rw [sub_one_mul, mul_assoc, hQ.eq, two_mul, add_sub_cancel_right]
  have h_right : Q * (2 * Q - 1) = Q := by linear_combination (norm := noncomm_ring) 2 * hQ.eq
  have h_conj : (2 * Q - 1) * A * (2 * Q - 1) = A - 2 * crossPart Q A := by
    rw [crossPart]
    noncomm_ring
  have h_cross : (2 * Q - 1) * crossPart Q A * (2 * Q - 1) = -crossPart Q A := by
    calc (2 * Q - 1) * crossPart Q A * (2 * Q - 1)
        = (2 * Q - 1) * Q * A * (2 * Q - 1) + (2 * Q - 1) * A * (Q * (2 * Q - 1)) -
            2 * ((2 * Q - 1) * Q * A * (Q * (2 * Q - 1))) := by
          rw [crossPart]
          noncomm_ring
      _ = -crossPart Q A := by
          rw [h_left, h_right, crossPart]
          noncomm_ring
  rw [scaleCross, scaleCross, mul_add, add_mul, mul_sub _ A, sub_mul _ _ (2 * Q - 1),
    mul_smul_comm, smul_mul_assoc, h_conj, h_cross, neg_smul, smul_neg]
  noncomm_ring

/-- For an orthogonal projection `Q`, the crossing part `Q A (1 - Q) + (1 - Q) A Q` has the same
Frobenius norm as the commutator `⁅Q, A⁆`. -/
lemma norm_crossPart (hQ : IsStarProjection Q) : ‖crossPart Q A‖ = ‖⁅Q, A⁆‖ := by
  have h_eq : crossPart Q A = (2 * Q - 1) * ⁅Q, A⁆ := by
    rw [crossPart, Ring.lie_def]
    linear_combination (norm := noncomm_ring) -2 * hQ.isIdempotentElem.eq * A
  rw [h_eq, frobenius_norm_mul_of_unitary
    (Unitary.star_mul_self_of_mem hQ.two_mul_sub_one_mem_unitary)]

/-- For an orthogonal projection `Q`, removing from `A` its crossing part
`Q A (1 - Q) + (1 - Q) A Q` does not increase the Frobenius norm. -/
lemma norm_sub_crossPart_le (hQ : IsStarProjection Q) : ‖A - crossPart Q A‖ ≤ ‖A‖ := by
  -- The matrix is the mean of `A` and of its conjugate by the unitary matrix `2 Q - 1`.
  have h_unitary : 2 * Q - 1 ∈ unitary (Matrix n n ℂ) := hQ.two_mul_sub_one_mem_unitary
  have h_left {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
      ‖U * X‖ = ‖X‖ := frobenius_norm_mul_of_unitary (Unitary.star_mul_self_of_mem hU) X
  have h_conj : ‖(2 * Q - 1) * A * (2 * Q - 1)‖ = ‖A‖ := by
    rw [mul_assoc, h_left h_unitary, ← norm_star, star_mul, h_left (Unitary.star_mem h_unitary),
      norm_star]
  have h_mean : (2 : ℝ) • (A - crossPart Q A) = A + (2 * Q - 1) * A * (2 * Q - 1) := by
    rw [crossPart, two_smul]
    noncomm_ring
  have h_norm : 2 * ‖A - crossPart Q A‖ ≤ ‖A‖ + ‖A‖ := by
    grw [← norm_smul_of_nonneg zero_le_two, h_mean, norm_add_le, h_conj]
  linarith

/-- Let `Q` be an orthogonal projection, `‖A‖ ≤ δ` and `‖⁅Q, A⁆‖ ≤ ζ` (Frobenius norms). Multiplying
the crossing part `Q A (1 - Q) + (1 - Q) A Q` of `A` by `τ` with `‖τ‖ ζ ≤ δ` gives a matrix of norm
at most `2 δ`. -/
lemma norm_scaleCross_le (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) (hζ : ‖⁅Q, A⁆‖ ≤ ζ) {τ : ℂ}
    (hτ : ‖τ‖ * ζ ≤ δ) : ‖scaleCross Q A τ‖ ≤ 2 * δ :=
  calc ‖scaleCross Q A τ‖ ≤ ‖A‖ + ‖τ‖ * ‖⁅Q, A⁆‖ := by
        grw [scaleCross, norm_add_le, norm_smul, norm_sub_crossPart_le hQ, norm_crossPart hQ]
    _ ≤ 2 * δ := by grw [hA, hζ, hτ, two_mul]

lemma differentiable_matrix_det : Differentiable ℂ (det : Matrix n n ℂ → ℂ) := by
  -- The Leibniz formula makes it a polynomial in the entries.
  have h_entry (i j : n) : Differentiable ℂ fun X : Matrix n n ℂ ↦ X i j :=
    (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable
  rw [funext (det_apply' (n := n) (R := ℂ))]
  fun_prop

/-- The minor `det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is an entire function of the factor `τ` that
multiplies the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q` of the `Aᵢ`. -/
lemma differentiable_expMinor_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      expMinor Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_exp : Differentiable ℂ (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
    fun X ↦ (NormedSpace.exp_analytic X).differentiableAt
  have h_det : Differentiable ℂ (det : Matrix n n ℂ → ℂ) := differentiable_matrix_det
  unfold expMinor scaleCross
  fun_prop

/-- The sum `∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ` (the terms `i = j` halved) is an entire
function of the factor `τ` that multiplies the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q`. -/
lemma differentiable_logMinorQuadratic_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      logMinorQuadratic Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_trace : Differentiable ℂ (trace : Matrix n n ℂ → ℂ) :=
    (traceLinearMap n ℂ ℂ).toContinuousLinearMap.differentiable
  unfold logMinorQuadratic crossTraceSum crossTrace scaleCross
  fun_prop

/-- Schwarz's lemma for an even function: if `f` is holomorphic and bounded by `C` on the disc of
radius `R`, even, and zero at the origin, then `‖f z‖ ≤ C (‖z‖ / R) ^ 2` on the disc. -/
lemma norm_le_mul_sq_of_even {f : ℂ → ℂ} {R C : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (h_even : ∀ w : ℂ, f (-w) = f w)
    (h_zero : f 0 = 0) (h_bound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f w‖ ≤ C)
    (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ C * (‖z‖ / R) ^ 2 := by
  have hR : 0 < R := Metric.nonempty_ball.1 ⟨z, hz⟩
  have h_deriv_zero : deriv f 0 = 0 := by
    simpa [h_even, self_eq_neg] using deriv_comp_neg f 0
  have h_order : (fun w : ℂ ↦ f w - f 0) =o[nhds 0] fun w : ℂ ↦ ‖w - 0‖ ^ 1 := by
    simpa [h_deriv_zero] using
      (hf.differentiableAt (Metric.ball_mem_nhds 0 hR)).hasDerivAt.isLittleO.norm_right
  simpa [h_zero] using dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := C) hf
    (fun w hw ↦ by simpa [h_zero] using h_bound w hw) h_order hz

/-- For an idempotent `Q`, multiply the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q` of the `Aᵢ` by
`τ`, which gives `Bᵢ = scaleCross Q Aᵢ τ`. Then the rest `logMinorRemainder Q B₁ B₂ B₃`, the
principal logarithm of the quotient of `det (1 + Q (exp B₁ exp B₂ exp B₃ - 1))` by the exponential
of the traces `logMinorQuadratic` of first and second order, is an even function of `τ`. -/
lemma logMinorRemainder_scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    logMinorRemainder Q (scaleCross Q A₁ (-τ)) (scaleCross Q A₂ (-τ)) (scaleCross Q A₃ (-τ)) =
      logMinorRemainder Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_involution : (2 * Q - 1) * (2 * Q - 1) = 1 := by
    linear_combination (norm := noncomm_ring) 4 * hQ.eq
  have h_commute : Commute (2 * Q - 1) Q :=
    ((Commute.ofNat_left 2 Q).mul_left (.refl Q)).sub_left (.one_left Q)
  simpa only [scaleCross_neg hQ] using logMinorRemainder_conj h_involution h_commute

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.SteepParameters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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
# Steep parameters and the setting of Laplace's method

This file begins the localization near the compact subgroups. It concerns a group `S` that maps to
`U(ε) × U(η)`, for two vectors of signs `ε` and `η`, together with the parameters of two discrete
series. Let `μ` and `μ'` be the diagonal matrices of the weights of their lowest `K`-types. Among
other properties, the function `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` of the image `(g, g')` of
`s`, the difference of the two phases, is additive and purely imaginary.
The file defines the phase difference `New.HCParam.phase`, steep parameters, the properties
`New.DiscreteSeries.IsLaplaceDatum` and the integrand `New.HCParam.laplaceIntegrand`. It also
proves the polar decomposition of an invertible matrix.

## Main definitions and results

* `New.DiscreteSeries.IsLaplaceDatum`: the properties of `j : S →* U(ε) × U(η)` and `φ` that
  Laplace's method uses; `New.HCParam.laplaceIntegrand` is the function that is integrated.
* `New.DiscreteSeries.IsSteep`: the parameter `l` for the signs `ε` is steep with respect to `B`
  and the splitting `e : X ⊕ Fin M ≃ n` of the coordinates.

Notions from other files:
* `New.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `New.HCParam.lowestKType l`: the highest weight of the lowest `K`-type of the parameter `l`.
* `New.HCParam.dsCoeff l`: the matrix coefficient of that `K`-type, as a function of a matrix.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Localization` for related work.
-/

noncomputable section

section Localization

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder _root_.Int _root_.Finset.Int _root_.GRHReadable.New.HCParam

namespace New.DiscreteSeries

open _root_.MatrixOrder in
/-- Polar decomposition: an invertible matrix is a unitary matrix times a positive semidefinite
matrix. -/
lemma exists_unitary_mul_posSemidef {X : Type} [Fintype X] [DecidableEq X] {a : Matrix X X ℂ}
    (ha : IsUnit a) :
    ∃ k ∈ unitaryGroup X ℂ, ∃ z : Matrix X X ℂ, z.PosSemidef ∧ a = k * z := by
  let z : Matrix X X ℂ := CFC.abs a
  have hz : z.PosSemidef := (CFC.abs_nonneg a).posSemidef
  have hz_sq : z * z = aᴴ * a := CFC.abs_mul_abs a
  have hz_det : IsUnit z.det := (isUnit_iff_isUnit_det z).1
    (isUnit_of_mul_isUnit_left (y := z) (by simpa [hz_sq] using ha.star.mul ha))
  refine ⟨a * z⁻¹, mem_unitaryGroup_iff'.2 ?_, z, hz,
    (nonsing_inv_mul_cancel_right _ _ hz_det).symm⟩
  calc star (a * z⁻¹) * (a * z⁻¹) = z⁻¹ * (z * z) * z⁻¹ := by
        simp [hz_sq, star_eq_conjTranspose, hz.isHermitian.inv.eq, mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul_cancel_left _ _ hz_det, mul_nonsing_inv _ hz_det]

open _root_.Matrix.Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} (l : HCParam ε) {η : m → ℤˣ} (k : HCParam η)
  (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S → ℂ)

/-! ### The setting of Laplace's method -/

/-- The difference `tr (μ Y) - tr (μ' Y')` of the two phases at `x = (Y, Y')`, where `μ` and `μ'`
are the weights of the lowest `K`-types of `l` and `k`, as diagonal matrices. -/
def _root_.GRHReadable.New.HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) : ℂ :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

/-- The parameter `l` for the signs `ε` is steep with respect to `B` and the splitting
`e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the weight of the lowest
`K`-type is `0`; on the other `M` coordinates the signs are `+, -, +, …` and the weight decreases
strictly in `[-3 B, -B]`. -/
structure IsSteep : Prop where
  /-- The sign `ε` is `+1` on `X`. -/
  sign_inl (x : X) : ε (e (Sum.inl x)) = 1
  /-- On the other `M` indices the signs alternate, starting with `+1`. -/
  sign_inr (i : Fin M) : ε (e (Sum.inr i)) = (-1) ^ (i : ℕ)
  /-- The weight `l.lowestKType` of the lowest `K`-type is `0` on `X`. -/
  weight_eq_zero (x : X) : l.lowestKType (e (Sum.inl x)) = 0
  /-- On the other `M` indices the weight is strictly decreasing. -/
  weight_strictAnti : StrictAnti fun i : Fin M ↦ l.lowestKType (e (Sum.inr i))
  /-- On the other `M` indices the weight lies between `-3 B` and `-B`. -/
  weight_mem (i : Fin M) : (l.lowestKType (e (Sum.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

/-- The pair `(g - 1, g' - 1)` for the two components `g`, `g'` of `j s`. -/
abbrev subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

/-- The function to which Laplace's method applies: the coefficient of `l` at the first
component of `j s`, times the conjugate of the coefficient of `k` at the second, times
`exp (-φ s)`, for a function `φ` on `S` (under `IsLaplaceDatum`, the difference of the two phases).
-/
def _root_.GRHReadable.New.HCParam.laplaceIntegrand (s : S) : ℂ :=
  l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

/-- The properties of `j : S →* U(ε) × U(η)` and `φ` that Laplace's method uses: `l` is steep, the
difference of the two phases is an additive and imaginary function `φ`, the two traces agree, the
weights of `k` are nonnegative, at most `3 B` if `η` takes both signs, and zero on the image of
`τ`, where the signs are `+1`, and the image of `j` contains a diagonal copy of `U(X)`. -/
structure IsLaplaceDatum : Prop extends IsSteep l B e where
  /-- `φ s` is the difference of the two phases at `j s - 1`. -/
  phase_eq (s : S) : l.phase k (subOnePair j s) = φ s
  /-- The two components of `j s`, minus `1`, have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The function `φ` is additive. -/
  phase_mul (s t : S) : φ (s * t) = φ s + φ t
  /-- The function `φ` is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).re = 0
  /-- In the second factor the sign is `+1` and the weight `k.lowestKType` is `0` on the image
  of `τ`. -/
  sign_weight_right (x : X) : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  /-- The weight `k.lowestKType` is nonnegative, and at most `3 B` at each index whose sign
  differs from that of some other index; if `η` takes both signs, this is every index. -/
  weight_nonneg_and_le (i i' : m) : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  /-- The image of `j` contains a diagonal copy of `U(X)`, placed by `e` in the first factor and by
  `τ` in the second: `inclMatrix ℂ σ` is the matrix of the map `σ` of indices, whose column `x`
  is the standard basis vector at `σ x`. -/
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
    subOnePair j s =
      (inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ,
        inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

end New.DiscreteSeries

end Localization

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Positions
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.GlModule.IsCompactPrimitive _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Positions of a smaller unitary group, and the two traces

A position of `U(η)` in `U(ε)` consists of independent vectors `v₁, …, v_{j₀}` and an isometry `i₀`
into their orthogonal complement. It is stationary for two weights `μ`, `μ'` if `μ` moves `v_j` to
`v_{j + 1}` for `j < j₀` and compresses to `μ'` on the image of `i₀`, and `i₀` is the identity on
the common coordinates `X`. For a matrix `Y` that lowers the flag of the `v_j` together with its
adjoint, and induces `Y'` on the image of `i₀`, we compute `tr Y - tr Y'` and `tr μ Y - tr μ' Y'`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix of the signs `ε i = ±1`, and `USign ε` its unitary group.
* `HCParam ε` consists of the integer vectors on `n`, used as doubled Harish-Chandra parameters
  `l = 2 λ`; `l.lowestKType` is the weight of the lowest `K`-type and `intDiagonal w` the diagonal
  matrix of a weight `w`.
* `l.phase k (Y, Y')` is `tr μ Y - tr μ' Y'` for the weights `μ`, `μ'` of the lowest `K`-types of
  `l` and `k`.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The adjoint `A†` of `A : (ℂ^m, η) → (ℂ^n, ε)` for the two hermitian forms. -/
def formAdjoint (ε : n → ℤˣ) (η : m → ℤˣ) (A : Matrix n m ℂ) : Matrix m n ℂ :=
  signMatrix η * Aᴴ * signMatrix ε

/-- The columns `v₁, …, v_{j₀ - 1}` of `v = (v₁, …, v_{j₀})`, where `j₀ = d + 1`. -/
def initCols {d : ℕ} (v : Matrix n (Fin (d + 1)) ℂ) : Matrix n (Fin d) ℂ :=
  v.submatrix id Fin.castSucc

/-- A position of `U(η)` in `U(ε)`, where the ranks differ by `2 j₀ - 1` and `j₀ = d + 1`. It
consists of independent vectors `v₁, …, v_{j₀}`, the columns of `v`, whose pairings for the form
`ε` vanish except that the pairing of `v_{j₀}` with itself is `±1`, and of an isometry `i₀` into
their orthogonal complement. -/
structure IsPosition (ε : n → ℤˣ) (η : m → ℤˣ) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop where
  /-- The ranks differ by `2 j₀ - 1`. -/
  card_eq : Fintype.card n = Fintype.card m + 2 * d + 1
  /-- The vectors `v₁, …, v_{j₀}` are independent. -/
  independent : LinearIndependent ℂ v.col
  /-- The product of `v_i` and `v_j` vanishes unless `i = j = j₀`. -/
  gram_eq_zero (a b : Fin (d + 1)) :
    a ≠ Fin.last d ∨ b ≠ Fin.last d → (vᴴ * signMatrix ε * v) a b = 0
  /-- The pairing of `v_{j₀}` with itself, which can be negative, is `±1`. -/
  gram_last_eq_sign : (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = 1 ∨
    (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = -1
  /-- The map `i₀` is an isometry. -/
  isometry : i₀ᴴ * signMatrix ε * i₀ = signMatrix η
  /-- The image of `i₀` is orthogonal to `v₁, …, v_{j₀}`. -/
  orthogonal : i₀ᴴ * signMatrix ε * v = 0

/-- Let `A_{≤ j}` be the span of the columns `v₁, …, v_j` of `v`. Then `Y` maps `A_{≤ j}` into
`A_{≤ j - 1}` for `j ≤ j₀ = d + 1`, and `σ` is the sum of the coefficients of `v_j` in
`Y v_{j + 1}` over `j < j₀`, which is determined by `Y` if the `v_j` are independent. -/
def LowersFlag (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (Y : Matrix n n ℂ) (σ : ℂ) : Prop :=
  ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
    (∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N a b = 0) ∧
    Y * v = initCols v * N ∧
    ∑ a : Fin d, N a a.succ = σ

/-- `Y` acts by `Y'` on the image of `i₀`, modulo the span `A_{≤ j₀ - 1}` of `v₁, …, v_{j₀ - 1}`. -/
def InducesOn (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ) (Y : Matrix n n ℂ)
    (Y' : Matrix m m ℂ) : Prop :=
  ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C

/-- A stationary position. Let `μ`, `μ'` be the weights of the lowest `K`-types of `l`, `k`, as
diagonal matrices. Then `μ` moves `v_j` to `v_{j + 1}` for `j < j₀` and compresses to `μ'`, and `i₀`
is the identity on `ℂ^X`, where `e` and `e'` place `X` among the coordinates `n` and `m`. -/
structure IsStationary {ε : n → ℤˣ} {η : m → ℤˣ} (l : HCParam ε) (k : HCParam η) {L L' : ℕ}
    (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop extends IsPosition ε η d v i₀ where
  /-- `μ v_j = v_{j + 1}` for `j < j₀`. -/
  shift : intDiagonal l.lowestKType * initCols v = v.submatrix id Fin.succ
  /-- `i₀† μ i₀ = μ'`. -/
  adjoint_weight_mul_eq : formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ = intDiagonal
    k.lowestKType
  /-- `i₀ = 1` on `ℂ^X`. -/
  apply_inl (i : n) (x : X) : i₀ i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0

variable {ε : n → ℤˣ} {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

section Adjoint

/-- The adjoint for the forms reverses products: `(A A')† = A'† A†`. -/
lemma formAdjoint_mul {p : Type} [Fintype p] {κ : p → ℤˣ} [DecidableEq p] (A : Matrix n m ℂ)
    (A' : Matrix m p ℂ) : formAdjoint ε κ (A * A') = formAdjoint η κ A' * formAdjoint ε η A := by
  simp only [formAdjoint, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signMatrix η) (signMatrix η), signMatrix_mul_self, Matrix.one_mul]

lemma formAdjoint_sub (A A' : Matrix n m ℂ) :
    formAdjoint ε η (A - A') = formAdjoint ε η A - formAdjoint ε η A' := by
  simp only [formAdjoint, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma formAdjoint_formAdjoint (A : Matrix n m ℂ) : formAdjoint η ε (formAdjoint ε η A) = A := by
  simp [formAdjoint, conjTranspose_mul, IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc,
    signMatrix_mul_self, ← Matrix.mul_assoc (signMatrix ε) (signMatrix ε)]

lemma formAdjoint_one : formAdjoint ε ε (1 : Matrix n n ℂ) = 1 := by
  rw [formAdjoint, conjTranspose_one, Matrix.mul_one, signMatrix_mul_self]

/-- On the group `U(ε)` the adjoint for the form is the inverse. -/
lemma formAdjoint_val (g : USign ε) :
    formAdjoint ε ε ((g : GL n ℂ) : Matrix n n ℂ) = ((g⁻¹ : USign ε) : Matrix n n ℂ) :=
  (U.coe_inv IsHermitianInvolution.mul_self g).symm

/-- For `g` in `U(ε)` the adjoint of `g - 1` is `g⁻¹ - 1`. -/
lemma formAdjoint_sub_one (g : USign ε) :
    formAdjoint ε ε (((g : GL n ℂ) : Matrix n n ℂ) - 1) =
      ((g⁻¹ : USign ε) : Matrix n n ℂ) - 1 := by
  rw [formAdjoint_sub, formAdjoint_val, formAdjoint_one]

/-- A map `A` with `A† A = 1` is an isometry. -/
lemma isometry_of_formAdjoint_mul_self {A : Matrix n m ℂ} (hA : formAdjoint ε η A * A = 1) :
    Aᴴ * signMatrix ε * A = signMatrix η := by
  simpa [formAdjoint, ← Matrix.mul_assoc, signMatrix_mul_self] using
    congrArg (signMatrix η * ·) hA

end Adjoint

namespace IsPosition

lemma formAdjoint_mul_self (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * i₀ = 1 := by
  simpa [formAdjoint, Matrix.mul_assoc, signMatrix_mul_self] using
    congrArg (signMatrix η * ·) hP.isometry

lemma formAdjoint_mul_vec (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * v = 0 := by
  simpa [formAdjoint, Matrix.mul_assoc] using congrArg (signMatrix η * ·) hP.orthogonal

lemma vec_orthogonal (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * i₀ = 0 := by
  simpa [IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc] using
    congrArg conjTranspose hP.orthogonal

lemma initCols_orthogonal (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * i₀ = 0 :=
  show (vᴴ * signMatrix ε * i₀).submatrix Fin.castSucc id = 0 by simp [hP.vec_orthogonal]

/-- In a position (`hP : IsPosition ε η d v i₀`), the span of all the columns of `v` is orthogonal,
for the form `ε`, to the span of its first `d` columns `initCols v`:
`vᴴ * signMatrix ε * initCols v = 0`. -/
lemma orthogonal_initCols (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * initCols v = 0 :=
  Matrix.ext fun a b ↦ hP.gram_eq_zero a b.castSucc (Or.inr b.castSucc_ne_last)

/-- In a position (`hP : IsPosition ε η d v i₀`), the span of the first `d` columns `initCols v` of
`v` is orthogonal, for the form `ε`, to the span of all the columns of `v`:
`(initCols v)ᴴ * signMatrix ε * v = 0`. -/
lemma initCols_isotropic (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * v = 0 :=
  Matrix.ext fun a b ↦ hP.gram_eq_zero a.castSucc b (Or.inl a.castSucc_ne_last)

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent, and `i₀` is an isometry into their orthogonal complement for the
forms with signs `η` and `ε`. Then some matrix `Z` gives coordinates along all the `v_j` and
vanishes on the image of `i₀`: it satisfies `Z i₀ = 0` and `Z v = 1`. -/
lemma exists_mul_eq_zero_and_mul_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin (d + 1)) n ℂ, Z * i₀ = 0 ∧ Z * v = 1 := by
  obtain ⟨T, hT⟩ : HasLeftInv v := .of_ker_le_bot
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 hP.independent) : v.mulVecLin.ker = ⊥).le
  -- Project away from the image of `i₀` first.
  refine ⟨T * (1 - i₀ * formAdjoint ε η i₀), ?_, ?_⟩
  · simp [Matrix.mul_assoc, Matrix.sub_mul, hP.formAdjoint_mul_self]
  · simp [Matrix.mul_assoc, Matrix.sub_mul, hP.formAdjoint_mul_vec, hT]

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent, and `i₀` is an isometry into their orthogonal complement for the
forms with signs `η` and `ε`. Then some matrix `Z` gives coordinates along the first `j₀ - 1` of
these vectors, the columns of `initCols v`, and vanishes on the image of `i₀`. -/
lemma exists_mul_eq_zero_and_mul_initCols_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ := hP.exists_mul_eq_zero_and_mul_eq_one
  refine ⟨Z.submatrix Fin.castSucc id, congrArg (·.submatrix Fin.castSucc id) hZ_zero, ?_⟩
  show (Z * v).submatrix Fin.castSucc Fin.castSucc = 1
  rw [hZ_one, submatrix_one _ (Fin.castSucc_injective d)]

/-- The columns of `i₀` and the vectors `v₁, …, v_{j₀}` of a position are independent. -/
lemma hasLeftInv (hP : IsPosition ε η d v i₀) : HasLeftInv (fromCols i₀ v) := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ := hP.exists_mul_eq_zero_and_mul_eq_one
  exact ⟨fromRows (formAdjoint ε η i₀) Z, by
    simp [hP.formAdjoint_mul_self, hP.formAdjoint_mul_vec, hZ_zero, hZ_one]⟩

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent, their pairings for the form with signs `ε` vanish except
that of `v_{j₀}` with itself, which is `±1`, and `i₀` is an isometry into their orthogonal
complement. Let `A` be the span of `v₁, …, v_{j₀ - 1}`, the columns of `initCols v`. If the columns
of `M` are orthogonal to `A`, then they are linear combinations, with coefficient matrix `T`, of
the columns of `i₀` and of `v`. -/
lemma exists_eq_of_orthogonal (hP : IsPosition ε η d v i₀) {p : Type} {M : Matrix n p ℂ}
    (hM : (initCols v)ᴴ * signMatrix ε * M = 0) :
    ∃ T : Matrix (m ⊕ Fin (d + 1)) p ℂ, M = fromCols i₀ v * T := by
  -- The span of the columns lies in the kernel of the pairing with `A`, and the dimensions agree.
  obtain ⟨W, hW⟩ : ∃ W : Matrix (m ⊕ Fin (d + 1)) n ℂ, W * fromCols i₀ v = 1 := hP.hasLeftInv
  obtain ⟨Z, -, hZ⟩ : ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 :=
    hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  set combination : (m ⊕ Fin (d + 1) → ℂ) →ₗ[ℂ] n → ℂ := (fromCols i₀ v).mulVecLin
  set pairing : (n → ℂ) →ₗ[ℂ] Fin d → ℂ := ((initCols v)ᴴ * signMatrix ε).mulVecLin
  have h_inj : Function.Injective combination :=
    Function.LeftInverse.injective (g := W.mulVec) fun x ↦ by
      rw [mulVecLin_apply, mulVec_mulVec, hW, one_mulVec]
  have h_right : (initCols v)ᴴ * signMatrix ε * (signMatrix ε * Zᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signMatrix ε), signMatrix_mul_self, Matrix.one_mul,
      ← conjTranspose_mul, hZ, conjTranspose_one]
  have h_surj : Function.Surjective pairing :=
    Function.RightInverse.surjective (g := (signMatrix ε * Zᴴ).mulVec) fun x ↦ by
      rw [mulVecLin_apply, mulVec_mulVec, h_right, one_mulVec]
  have h_eq : LinearMap.range combination = LinearMap.ker pairing := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, mul_fromCols, hP.initCols_orthogonal,
        hP.initCols_isotropic, fromCols_zero, mulVecLin_zero]
    · have h_combination_rank :
          Module.finrank ℂ (LinearMap.range combination) = Fintype.card m + (d + 1) := by
        simp [LinearMap.finrank_range_of_inj h_inj]
      have h_pairing_rank : Module.finrank ℂ (LinearMap.range pairing) = d := by
        rw [LinearMap.range_eq_top.2 h_surj, finrank_top, Module.finrank_fin_fun]
      have h_rank : d + Module.finrank ℂ (LinearMap.ker pairing) = Fintype.card m + 2 * d + 1 := by
        simpa [h_pairing_rank, hP.card_eq] using pairing.finrank_range_add_finrank_ker
      omega
  have h_col (j : p) : ∃ x : m ⊕ Fin (d + 1) → ℂ, combination x = Mᵀ j := by
    rw [← LinearMap.mem_range, h_eq, LinearMap.mem_ker]
    exact funext fun a ↦ congrFun₂ hM a j
  choose T hT using h_col
  exact ⟨(of T)ᵀ, Matrix.ext fun i j ↦ (congrFun (hT j) i).symm⟩

/-- Let `(v, i₀)` be a position (`IsPosition`); only the independence of the columns
`v₁, …, v_{j₀}` of `v`, where `j₀ = d + 1`, matters here. Let `Y` lower their flag
(`LowersFlag`): it sends `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`. Then the
sum `σ` of the coefficients of `v_j` in `Y v_{j + 1}` is determined by `Y`. -/
lemma lowersFlag_unique (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {σ σ' : ℂ}
    (hσ : LowersFlag d v Y σ) (hσ' : LowersFlag d v Y σ') : σ = σ' := by
  obtain ⟨N, -, hN, rfl⟩ := hσ
  obtain ⟨N', -, hN', rfl⟩ := hσ'
  obtain ⟨Z, -, hZ⟩ := hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  have h_eq : N = N' :=
    calc N = Z * (initCols v * N) := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
      _ = Z * (initCols v * N') := by rw [← hN, hN']
      _ = N' := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  rw [h_eq]

end IsPosition

/-- Let `g₁ - 1` and `g₂ - 1` lower the flag of the columns `v₁, …, v_{d + 1}` of `v`
(`LowersFlag`): they send `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`, and the
coefficients of `v_j` in the images of the `v_{j + 1}` add up to `σ₁` and to `σ₂`. Then
`g₁ g₂ - 1` lowers the flag with sum `σ₁ + σ₂`, as `(g₁ - 1) (g₂ - 1)` lowers it by two steps. -/
lemma LowersFlag.mul {g₁ g₂ : Matrix n n ℂ} {σ₁ σ₂ : ℂ} (h₁ : LowersFlag d v (g₁ - 1) σ₁)
    (h₂ : LowersFlag d v (g₂ - 1) σ₂) : LowersFlag d v (g₁ * g₂ - 1) (σ₁ + σ₂) := by
  have h_prod : g₁ * g₂ - 1 = g₁ - 1 + (g₂ - 1) + (g₁ - 1) * (g₂ - 1) := by noncomm_ring
  rw [h_prod]
  generalize g₁ - 1 = Y₁, g₂ - 1 = Y₂ at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁_tri, hN₁, rfl⟩ := h₁
  obtain ⟨N₂, hN₂_tri, hN₂, rfl⟩ := h₂
  have h_two_steps (a : Fin d) (b : Fin (d + 1)) (hba : b.val ≤ a.val + 1) :
      (N₁.submatrix id Fin.castSucc * N₂) a b = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun (t : Fin d) _ ↦ mul_eq_zero.2 ?_
    exact (le_or_gt t.val a.val).imp (hN₁_tri a t.castSucc) fun hat ↦ hN₂_tri t b (by omega)
  have hN₁_init : Y₁ * initCols v = initCols v * N₁.submatrix id Fin.castSucc :=
    congrArg (·.submatrix id Fin.castSucc) hN₁
  refine ⟨N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂, fun a b hba ↦ ?_, ?_, ?_⟩
  · simp [hN₁_tri a b hba, hN₂_tri a b hba, h_two_steps a b (by omega)]
  · show (Y₁ + Y₂ + Y₁ * Y₂) * v =
      initCols v * (N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hN₁, hN₂]
    rw [← Matrix.mul_assoc, hN₁_init, Matrix.mul_assoc]
  · -- The product term vanishes next to the diagonal.
    simp [sum_add_distrib, h_two_steps]

variable {l : HCParam ε} {k : HCParam η} {L L' : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}

/-- In a stationary position `(v, i₀)` for the parameters `l` and `k` let `μ` be the weight of the
lowest `K`-type of `l`, as a diagonal matrix. Then `μ ^ a v₁ = v_{a + 1}` for `a < j₀ = d + 1`. -/
lemma IsStationary.pow_mulVec_col_zero (hP : IsStationary l k e e' d v i₀) (a : Fin (d + 1)) :
    intDiagonal l.lowestKType ^ a.val *ᵥ v.col 0 = v.col a := by
  induction a using Fin.induction with
  | zero => simp
  | succ a ih =>
    rw [Fin.val_succ, pow_succ', ← mulVec_mulVec, ← Fin.val_castSucc, ih]
    exact congrArg (·.col a) hP.shift

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. If `a + b ≤ 2 d`, the pairing
of `μ ^ a v₁` and `μ ^ b v₁` for the hermitian form with signs `ε` is the pairing of `v_{j₀}` with
itself (which is `±1`) if `a + b = 2 d`, and `0` otherwise. -/
lemma IsStationary.gram_pow_mulVec (hP : IsStationary l k e e' d v i₀) {a b : ℕ}
    (hab : a + b ≤ 2 * d) :
    star (intDiagonal l.lowestKType ^ a *ᵥ v.col 0) ⬝ᵥ
        signMatrix ε *ᵥ intDiagonal l.lowestKType ^ b *ᵥ v.col 0 =
      if a + b = 2 * d then (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) else 0 := by
  -- As `μ` is self-adjoint, the product depends only on `a + b`.
  set μ : Matrix n n ℂ := intDiagonal l.lowestKType with hμ
  have h_gram_eq_pow_add (a b : ℕ) :
      star (μ ^ a *ᵥ v.col 0) ⬝ᵥ signMatrix ε *ᵥ μ ^ b *ᵥ v.col 0 =
      star (v.col 0) ⬝ᵥ (signMatrix ε * μ ^ (a + b)) *ᵥ v.col 0 := by
    have h_adj : (μ ^ a)ᴴ * signMatrix ε = signMatrix ε * μ ^ a := by
      simp [hμ, signMatrix, diagonal_pow, diagonal_conjTranspose, mul_comm]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h_adj, pow_add,
      Matrix.mul_assoc]
  -- Write `a + b = a' + b'` with `a', b' ≤ d`; then the product is that of two of the `v_j`.
  obtain ⟨a', b', h_split⟩ : ∃ a' b' : Fin (d + 1), a + b = a'.val + b'.val :=
    ⟨⟨min (a + b) d, by omega⟩, ⟨a + b - min (a + b) d, by omega⟩, by simp⟩
  have h_gram : star (v.col a') ⬝ᵥ signMatrix ε *ᵥ v.col b' = (vᴴ * signMatrix ε * v) a' b' :=
    (congrFun₂ (Matrix.mul_assoc vᴴ (signMatrix ε) v) a' b').symm
  rw [h_gram_eq_pow_add, h_split, ← h_gram_eq_pow_add, hP.pow_mulVec_col_zero,
    hP.pow_mulVec_col_zero, h_gram]
  split_ifs with h_eq
  · rw [Fin.eq_last_of_not_lt (i := a') (by omega), Fin.eq_last_of_not_lt (i := b') (by omega)]
  · exact hP.gram_eq_zero a' b' (by grind)

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.WithLp _root_.GRHReadable.Subgroup _root_.Subgroup _root_.CStarRing _root_.InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

attribute [local simp] _root_.GRHReadable.New.norm_J₁
/-- The operator norm of a matrix is the norm of the sum of the rank-one operators given by its
columns. -/
lemma norm_sum_rankOne_col {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    ‖∑ j : n, rankOne ℂ (toLp 2 (Z · j)) (PiLp.single 2 j (1 : ℂ))‖ = ‖Z‖ := by
  rw [l2_opNorm_def]
  congr 1
  ext
  simp [mulVec_eq_sum, inner]

/-- Cauchy–Schwarz for the form `h` with matrix `J₁`: `|h(v, w)| ≤ ‖v‖ * ‖w‖`. -/
lemma norm_inner_J₁_le {v w : EuclideanSpace ℂ 𝔰.BesselIndex} :
    ‖⟪v, toEuclideanLin 𝔰.J₁ w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := by
  -- The operator norm of `𝔰.J₁` is one.
  grw [norm_inner_le_norm]
  gcongr
  simpa [toLpLin_apply] using 𝔰.J₁.l2_opNorm_mulVec w

/-- Let h(v, w) = ⟪v, J₁ w⟫ be the hermitian form with Gram matrix `𝔰.J₁`, `𝔰.G₁` its unitary group
and f_a the `a`-th vector of the frame (e₁, …, e_ϱ, z); `frameVector y a` is y⁻¹ f_a. For `γ` and
`y` in `𝔰.G₁`, the entry `realFrameGram γ a b` = h(f_a, γ f_b), a complex number, equals h(y⁻¹ f_a,
y⁻¹ γ f_b). -/
theorem realFrameGram_eq_inner (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) :
    realFrameGram γ a b = ⟪frameVector y a, toEuclideanLin 𝔰.J₁ (frameVector (γ⁻¹ * y) b)⟫_ℂ := by
  -- `y⁻¹` preserves the form, so `J γ = (y⁻¹)ᴴ J (y⁻¹ γ)`; read off the entry `(a, b)`.
  have h_entry : realFrameGram γ a b = (y⁻¹.val.valᴴ * (𝔰.J₁ * (y⁻¹.val.val * γ.val.val)))
      (𝔰.besselFrame a) (𝔰.besselFrame b) := by
    simp only [← mul_assoc, mem_U.1 y⁻¹.property]
    rfl
  rw [h_entry]
  -- both sides are the same dot product of the two frame vectors
  exact dotProduct_comm ..

/-! ### Gram–Schmidt for the frame -/

end New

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

/-! ### Constants -/

/-! ### The scaled length and the bounds at a real place -/

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end


