-- Prove2me | Definitions.hex_86.hex_4e.Def_GRHReadableT045
-- name    : GRHReadableT045
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:18:10.739324+00:00
-- url     : https://prove2.me/theorems/864e24f4-65f0-5d05-b7c3-bc55b7f72b53
-- title:
--   Definitions bundle GRHReadableT045 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 118 declarations of that development: 24 definitions, 3 inductive types or structures, 1 instance and 90 theorems. The definitions and types are `GRHReadable.New.ColumnFilling`, `GRHReadable.New.DiscreteSeries.bumpDeriv`, `GRHReadable.New.GL.squarePart`, `GRHReadable.New.GlModule.restrictTo`, `GRHReadable.New.HCParam.rootCone`, `GRHReadable.New.IncreasingMap`, `GRHReadable.New.IsKDominant`, `GRHReadable.New.Space.IsAutomorphic`, `GRHReadable.New.Space.IsForm`, `GRHReadable.New.Space.ratMap`, `GRHReadable.New.ThetaKernel`, `GRHReadable.New.basicCosetRep`, `GRHReadable.New.cmConj`, `GRHReadable.New.diagTorusK`, `GRHReadable.New.enumSubset`, `GRHReadable.New.fillingMatrix`, `GRHReadable.New.fillingMatrixOver`, `GRHReadable.New.fillingPoly`, `GRHReadable.New.fillingRows`, `GRHReadable.New.heckePoly`, `GRHReadable.New.realConv`, `GRHReadable.New.residueKer`, `GRHReadable.New.residueOrZero`, `GRHReadable.New.rightDeriv`, `GRHReadable.New.rightDerivMatrix`, `GRHReadable.New.smoothMatrixFunctions.mulRightDeriv`, `GRHReadable.New.unitaryLiePart`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.CM.Integrality.TorsionValues`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.FlenstedJensen.RightDerivatives`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GLn.SchurModule.TensorModel`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.General.LinearAlgebra.MinorProducts`, `Lib.General.LinearAlgebra.PolarDecomposition`, `Lib.LocalGL.Iwahori.ParahoricStructure`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Unramified.HeckeGL`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT033` and `GRHReadableT035` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067`, `GRHReadableT068`, `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072`, `GRHReadableT073` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_ad.hex_90.Def_GRHReadableT033
import Definitions.hex_75.hex_d6.Def_GRHReadableT035

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

theorem HCParam.HasGap.mono (hg : l.HasGap h) (h_le : h' ≤ h) : l.HasGap h' :=
  { hg with gap i j h_ne := by linarith [hg.gap i j h_ne] }

end New

end RhoArithmetic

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

/-- The weight w is K-dominant for the order o: w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j. -/
def IsKDominant : Prop := ∀ i j : n, ε i = ε j → o i < o j → w j ≤ w i

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors

This file treats representations of the unitary group `New.U J` (the matrices g with gᴴJg = J) and
modules over `gl n` (`New.GlModule`), where `E_ab` acts by `New.GlModule.E`. Signs `ε : n → ℤˣ` fix
the compact subgroup `K`. They split `gl n` into 𝔨, spanned by the `E_ab` with `ε_a = ε_b`, and 𝔭,
spanned by the others. An integer vector `l` (a `New.HCParam ε`, read as 2λ) orders the indices, and
`E_ab` raises when `l_b < l_a`. For a symmetric relation r on the indices, `New.twoRho l r` is the
sum of the roots e_a − e_b with r(a, b) that are positive for this order. `New.GlModule.casimirK` is
the sum of `E_ab E_ba` over the pairs with `ε_a = ε_b`. For the constant sign it is the full Casimir
operator of `gl n`. κ_λ = |λ|² − |ρ|² is `New.HCParam.casimirValue l`, where ρ in this formula is
the half sum of the positive roots.

## Main definitions and results

* `New.GlModule`: a module over the Lie algebra of complex matrices; `New.GlModule.E` is the action
  of an elementary matrix, `New.GlModule.casimir` and `New.GlModule.casimirK` are Casimir operators.
* `New.IsUnitaryRep`: a representation on a normed space that is strongly continuous, of polynomial
  growth, and preserves a positive definite hermitian form.
* `New.IsDerivedAction`, `New.GlModule.IsCoeffMap`: the module is the derivative of a
  representation, or of a family of linear maps indexed by the group, along `New.expU` (the matrix
  exponential).
* `New.IsUnitaryCasimirGe`: the inner product is invariant, ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, and
  the full Casimir operator is bounded below by κ_λ.
* `New.HCParam.IsKHighest.casimirK_eq_smul`: if `l.HasGap g`, the Casimir operator of 𝔨 acts on a
  K-highest vector by `New.HCParam.casimirKValue`.
* `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`: if `l.HasGap g`, the inner product is
  invariant and the full Casimir operator is bounded below by κ_λ, a nonzero K-highest vector of
  weight Λ + ν gives Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³.

## Relation to the literature

Lowest K-type and Casimir value are known to determine a discrete series coefficient, via analytic
vectors. See `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`.
-/

noncomputable section

/-!
## Modules over gl_n and unitary representations of unitary groups

* `New.HCParam.IsKHighest`, `New.HCParam.rootCone`: `K`-highest vectors and the cone of positive
  roots.
-/

section RepresentationDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Matrix.Norms.L2Operator

namespace New

variable {n : Type} [Fintype.{0} n] [DecidableEq n]
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
variable {J : Matrix n n ℂ} (A : ℕ) (π : U J →* X →L[ℂ] X)
variable {ε : n → ℤˣ} (l : HCParam ε) (ι : M →ₗ[ℂ] X) (ρ : GlModule n M)

/-- For a gl_n(ℂ)-module and a subspace stable under all X, the gl_n(ℂ)-module structure on that
subspace obtained by restricting the action. -/
def GlModule.restrictTo (p : Submodule ℂ M) (h : ∀ X : Matrix n n ℂ, p ∈ (ρ X).invtSubmodule) :
    GlModule n p where
  ρ :=
    { toFun X := (ρ X).restrict (h X)
      map_add' := by aesop
      map_smul' := by aesop }
  map_bracket := by aesop (add simp map_bracket)

/-- The cone of the positive roots for the order given by `l`, described by duality: the integer
vectors `β` with `o ⬝ᵥ β ≤ 0` for every integer vector `o` that strictly reverses the order of
`l` (`l j < l i` implies `o i < o j`). A root `e_a - e_b` with `l b < l a` pairs with such an
`o` to `o a - o b < 0`, so sums of these roots lie in the cone. -/
def HCParam.rootCone : Set (n → ℤ) :=
  {β : n → ℤ | ∀ o : n → ℤ, (∀ i j : n, l j < l i → o i < o j) → o ⬝ᵥ β ≤ 0}

end New

end RepresentationDefs

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

/-!
## Commutation relations and Casimir operators on the filtration

* `New.GlModule.casimirK_one_adTwist`: the full Casimir operator is unchanged by the twist
  `New.GlModule.adTwist`.
-/

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.smoothMatrixFunctions end GRHReadable.New.smoothMatrixFunctions
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Right derivatives and bump convolution for smooth functions on U(p,q)

The file develops differential calculus on `U(p,q) = New.USign ε = U(diag ε)`. A smooth function on
the group is by definition the restriction of a smooth function on the matrix space, so no manifold
structure is needed. Continuous functions are convolved with compactly supported smooth functions
(bumps).

## Main definitions and results

* `New.smoothMatrixFunctions`, `New.SmoothU`: smooth `E`-valued functions on matrices, and their
  restrictions.
* `New.rightDerivMatrix`, `New.rightDeriv`: `gl_n(ℂ)` acts on them by right derivatives. An element
  `Y` of the real Lie algebra `New.unitaryLie J` acts by `f ↦ (x ↦ df_x(x Y))`, and the action
  extends `ℂ`-linearly through the splitting `X = Y₁ + i Y₂` of `New.eq_unitaryLiePart_add_I_smul`.
* `New.DiscreteSeries.Bumps`, `New.DiscreteSeries.bumpDeriv`: the smooth compactly supported
  functions, and the action on them of `gl n` by right derivatives.
* `New.DiscreteSeries.smear`: for continuous `F`, the linear map `α ↦ (g ↦ ∫ y, α y⁻¹ • F (g * y))`.
* `New.DiscreteSeries.hasDerivAt_smear`, `New.DiscreteSeries.rightDeriv_smear`: a right derivative
  of the convolution falls on `α`.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U J` of the diagonal matrix
  `J = diag ε`, which is `New.signMatrix ε`. For `g` in the group, `g.val.val` is its matrix.
* `New.unitaryLie`: the Lie algebra of `U J`, the real vector space of complex matrices `X` with
  `Xᴴ * J + J * X = 0`.
* `New.expU`: for `X` in `New.unitaryLie J`, the matrix exponential of `X` as an element of `U J`.
* `New.GlModule`: a `gl_n(ℂ)`-module structure on a complex vector space `M`, that is, a linear map
  from `n × n` matrices to endomorphisms of `M` that respects commutators.

## Relation to the literature

They are used for the function of Flensted-Jensen, the coefficient of the lowest K-type of a
discrete series (see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`), and for two known results:
Schur orthogonality, and the fact that coefficients of integrable discrete series are cusp forms
(see `Lib.DiscreteSeries.CuspKernel`).
-/

noncomputable section

/-! ## Right derivatives of smooth functions as a gl_n-module -/

namespace New

open _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.NormedSpace _root_.Topology _root_.GRHReadable.New.U _root_.Matrix.Norms.L2Operator _root_.VectorField _root_.ContDiff _root_.Ring _root_.Module _root_.Matrix.Module

section

/-! ### Smooth functions and the exponential map -/

open _root_.GRHReadable.New.smoothMatrixFunctions _root_.GRHReadable.New.IsHermitianInvolution _root_.ContinuousLinearMap

section Exponential

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- For `g` in the unitary group `U J` and `Y` in its Lie algebra, the matrix of the curve
`s ↦ g exp(s Y)` has derivative `g exp(t Y) Y` at `t`. -/
theorem hasDerivAt_expU (Y : unitaryLie J) (g : U J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val) ((g * expU (t • Y)).val.val * Y) t := by
  simpa [mul_assoc] using (hasDerivAt_exp_smul_const Y.val t).const_mul g.val.val

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

section Action

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The action induced on the range of a linear map -/

section Range

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Type*} [AddCommGroup N] [Module ℂ N]

omit [DecidableEq n] in
/-- The action induced by `ρ` on the range of `ι` sends `ι x` to `ι (X x)`. -/
theorem GlModule.onRange_apply (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ X : Matrix n n ℂ, ι.ker ≤ ι.ker.comap (ρ X)) (X : Matrix n n ℂ) (x : M) :
    ρ.onRange ι h_ker X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) := by
  ext
  simp [onRange, LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image]

end Range

/-! ### The splitting of `gl_n(ℂ)` and derivatives along linear vector fields -/

/-- The component `(X - J⁻¹ Xᴴ J) / 2`, with `J = diag ε`, of a complex matrix `X` in the real Lie
algebra `𝔲` of `U(diag ε)`, for the splitting `gl_n(ℂ) = 𝔲 ⊕ i𝔲` (see
`eq_unitaryLiePart_add_I_smul`). -/
def unitaryLiePart (X : Matrix n n ℂ) : unitaryLie (signMatrix ε) :=
  ⟨(2⁻¹ : ℝ) • (X - (signMatrix ε)⁻¹ * Xᴴ * signMatrix ε), by
    simp [unitaryLie, isHermitian.inv.eq, isHermitian.eq, mul_assoc, sub_mul, det_ne_zero, mul_sub]⟩

/-- Every complex matrix `X` is `Y₁ + i Y₂`, where `Y₁ = unitaryLiePart ε X` and
`Y₂ = unitaryLiePart ε (-i X)` are the components of `X` and `-i X` in the real Lie algebra of
`U(diag ε)`. -/
theorem eq_unitaryLiePart_add_I_smul (X : Matrix n n ℂ) :
    X = unitaryLiePart ε X + I • (unitaryLiePart ε (-I • X) : Matrix n n ℂ) := by
  ext i j
  suffices h : ∀ a b : ℂ, a = 2⁻¹ * (a - b) + I * (2⁻¹ * (-(I * a) - I * b)) by
    simpa [unitaryLiePart] using h (X i j) (((signMatrix ε)⁻¹ * Xᴴ * signMatrix ε) i j)
  intro a b
  linear_combination 2⁻¹ * (a + b) * I_sq

/-- The derivative along the vector field `x ↦ x Y` on matrices: it sends a smooth function `f` to
`x ↦ df_x(x Y)`. -/
def smoothMatrixFunctions.mulRightDeriv (Y : Matrix n n ℂ) : End ℂ (smoothMatrixFunctions n E) where
  toFun f :=
    ⟨fun x ↦ fderiv ℝ f.val x ((mul ℝ (Matrix n n ℂ)).flip Y x),
      (contDiff_infty_iff_fderiv.1 f.property).right.clm_apply
        ((mul ℝ (Matrix n n ℂ)).flip Y).contDiff⟩
  map_add' f g := by
    ext x
    simp [fderiv_add (differentiable_coe f x) (differentiable_coe g x)]
  map_smul' c f := by
    ext x
    simp [fderiv_const_smul (differentiable_coe f x)]

/-! ### The action of `gl_n(ℂ)` by right derivatives -/

/-- Right derivatives on smooth functions of a matrix. For `X = Y₁ + i Y₂` with
`Y₁ = unitaryLiePart ε X` and `Y₂ = unitaryLiePart ε (-i X)` in the real Lie algebra of
`U(diag ε)`, `X` sends `f` to `x ↦ df_x(x Y₁) + i df_x(x Y₂)`. -/
def rightDerivMatrix : GlModule n (smoothMatrixFunctions n E) where
  ρ :=
    { toFun X :=
        mulRightDeriv (n := n) E (unitaryLiePart ε X) +
          I • mulRightDeriv (n := n) E (unitaryLiePart ε (-I • X))
      map_add' X Y := by
        ext f
        simp [mulRightDeriv, unitaryLiePart, smul_sub, mul_add, add_mul, mul_assoc]
        module
      map_smul' := fun ⟨a, b⟩ X ↦ by
        -- Write the scalar as `a + b * I` and expand.
        ext f
        simp [mulRightDeriv, unitaryLiePart, mk_eq_add_mul_I, add_smul, smul_sub, mul_smul,
          smul_smul I, @smul_comm ℂ, mul_add, add_mul, mul_assoc]
        module }
  map_bracket X Y := by
    -- Fold the commutator of the two operators into their Lie bracket.
    refine .trans ?_ (lie_def ..)
    ext f
    -- The commutator of two derivatives of a smooth `f` is its derivative along the bracket of the
    -- fields; what is left is an identity between the components of `X` and `Y`.
    -- `flip_apply` is removed from the simp set so that the fields keep their linear form, and
    -- `decide` proves the side condition on the degree of smoothness.
    simp +decide [mulRightDeriv, lieBracket, -flip_apply,
      ← fderiv_apply_lieBracket (contDiffAt (n := ∞) f.property)]
    simp [unitaryLiePart, smul_sub, smul_smul I, @smul_comm ℂ, mul_sub, sub_mul, mul_assoc, mul_add,
      add_mul, det_ne_zero]
    module

/-- The right derivative on matrices of a smooth function `f` along `X = Y₁ + i Y₂`, with
`Y₁ = unitaryLiePart ε X` and `Y₂ = unitaryLiePart ε (-i X)`, is `df_x(x Y₁) + i df_x(x Y₂)`
at `x`. -/
theorem rightDerivMatrix_apply_apply (X : Matrix n n ℂ) (f : smoothMatrixFunctions n E)
    (x : Matrix n n ℂ) :
    (rightDerivMatrix ε E X f).val x =
      fderiv ℝ f.val x (x * unitaryLiePart ε X) +
        I • fderiv ℝ f.val x (x * unitaryLiePart ε (-I • X)) :=
  rfl

/-- If a smooth function on matrices vanishes on the group `U(diag ε)`, then so does its right
derivative along every complex matrix `X`. -/
theorem restrictU_rightDerivMatrix_eq_zero (X : Matrix n n ℂ) (f : smoothMatrixFunctions n E)
    (hf : restrictU ε E f = 0) : restrictU ε E (rightDerivMatrix ε E X f) = 0 := by
  funext g
  -- For `Y` in the real form, differentiate the zero function `t ↦ f (g * expU (t • Y))` at `0`.
  have h_real (Y : unitaryLie (signMatrix ε)) : fderiv ℝ f.val g.val.val (g.val.val * Y) = 0 := by
    have h_chain : HasDerivAt (fun t : ℝ ↦ f.val (g * expU (t • Y)).val.val)
        (fderiv ℝ f.val g.val.val (g.val.val * Y)) 0 := by
      simpa [Function.comp_def] using
        (differentiable_coe f _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expU Y g 0)
    -- the composite is the zero function
    exact h_chain.unique <|
      (hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun _ ↦ congrFun hf _)
  simp [rightDerivMatrix_apply_apply, h_real]

/-- The `gl_n(ℂ)`-module of smooth functions on `U(diag ε)` under complexified right derivatives:
the action that `rightDerivMatrix` induces on restrictions to the group, well defined by
`restrictU_rightDerivMatrix_eq_zero`. See `rightDeriv_restrictU` and `hasDerivAt_curve`. -/
def rightDeriv : GlModule n (SmoothU ε E) :=
  (rightDerivMatrix ε E).onRange (restrictU ε E) (restrictU_rightDerivMatrix_eq_zero ε E)

/-- The right derivative along `X` of the restriction to the group of a smooth function `F` on
matrices is the restriction of `rightDerivMatrix ε E X F`, its right derivative on matrices. -/
theorem rightDeriv_restrictU (X : Matrix n n ℂ) (F : smoothMatrixFunctions n E) :
    rightDeriv ε E X ((restrictU ε E).rangeRestrict F) =
      (restrictU ε E).rangeRestrict (rightDerivMatrix ε E X F) :=
  (rightDerivMatrix ε E).onRange_apply (restrictU ε E) (restrictU_rightDerivMatrix_eq_zero ε E) X F

end Action

section Properties

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Chain rule along a curve `γ` in the group `USign ε = U(diag ε)`: if the matrix of `γ` satisfies
`γ'(t) = γ(t) X`, then, for a smooth function `f` on the group, the derivative of `f ∘ γ` at `t` is
the right derivative `rightDeriv ε E X f` of `f` along `X` at `γ t`. -/
theorem hasDerivAt_curve (f : SmoothU ε E) {γ : ℝ → USign ε} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ f.val (γ s)) ((rightDeriv ε E X f).val (γ t)) t := by
  obtain ⟨F, rfl⟩ := (restrictU ε E).surjective_rangeRestrict f
  -- The curve stays in the group, so its logarithmic derivative `X` lies in the real Lie algebra.
  have h_conj : Xᴴ * signMatrix ε = -(signMatrix ε * X) := by
    simpa [logDerivU, hγ.deriv, ← mul_assoc, mem_U.1, (isHermitian (J := signMatrix ε)).eq] using
      conjTranspose_logDerivU hγ.differentiableAt 1
  have h_re : (unitaryLiePart ε X : Matrix n n ℂ) = X := by
    simp [unitaryLiePart, mul_assoc, h_conj, det_ne_zero, ← two_smul ℝ]
  have h_im : (unitaryLiePart ε (-(I • X)) : Matrix n n ℂ) = 0 := by
    simp [unitaryLiePart, mul_assoc, h_conj, det_ne_zero]
  -- So the right derivative of `F` at `γ t` is `dF (γ t X)`, and the chain rule applies.
  simpa [rightDeriv_restrictU, rightDerivMatrix_apply_apply, h_re, h_im, Function.comp_def] using
    (differentiable_coe F _).hasFDerivAt.comp_hasDerivAt t hγ

/-- For a smooth function `f` on the group `USign ε = U(diag ε)`, a point `g` of the group and `Y`
in its real Lie algebra, the derivative of `s ↦ f (g exp(s Y))` at `t` is the right derivative
`rightDeriv ε E Y f` of `f` along `Y` at `g exp(t Y)`. -/
theorem hasDerivAt_rightDeriv_expU (f : SmoothU ε E) (g : USign ε)
    (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (g * expU (s • Y)))
      ((rightDeriv ε E Y f).val (g * expU (t • Y))) t :=
  hasDerivAt_curve f (hasDerivAt_expU Y g t)

/-- Right derivatives of smooth functions on the group `USign ε = U(diag ε)` are local and commute
with continuous linear forms `L`: if `f' = L ∘ f` near `g`, then `X f' = L ∘ X f` near `g`, where
`X f = rightDeriv ε E X f` is the right derivative along the complex matrix `X`. -/
theorem rightDeriv_comp_clm {X : Matrix n n ℂ} {f : SmoothU ε E} {f' : SmoothU ε ℂ} {g : USign ε}
    (L : E →L[ℂ] ℂ) (h_germ : f'.val =ᶠ[𝓝 g] L ∘ f.val) :
    (rightDeriv ε ℂ X f').val =ᶠ[𝓝 g] L ∘ (rightDeriv ε E X f).val := by
  filter_upwards [h_germ.eventually_nhds] with y hy
  -- For `Y` in the real form, differentiate `f' = L ∘ f` along `t ↦ y * expU (t • Y)` at `0`.
  have h_real (Y : unitaryLie (signMatrix ε)) :
      (rightDeriv ε ℂ Y f').val y = L ((rightDeriv ε E Y f).val y) := by
    have h_tendsto : Filter.Tendsto (fun t : ℝ ↦ y * expU (t • Y)) (𝓝 0) (𝓝 y) :=
      Continuous.tendsto' (by fun_prop) 0 y (by simp)
    have h_deriv : HasDerivAt (fun t : ℝ ↦ f'.val (y * expU (t • Y)))
        (L ((rightDeriv ε E Y f).val (y * expU ((0 : ℝ) • Y)))) 0 :=
      ((hasDerivAt_rightDeriv_expU f y Y 0).map_clm L).congr_of_eventuallyEq
        (h_tendsto.eventually hy)
    simpa using (hasDerivAt_rightDeriv_expU f' y Y 0).unique h_deriv
  -- Both sides are complex linear in `X`.
  rw [eq_unitaryLiePart_add_I_smul ε X]
  simp [h_real]

end Properties

end

end New

/-! ## Convolution with bump functions and its right derivatives -/

section BumpConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ContinuousLinearMap _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

variable {ε}

/-- The `gl n`-module of smooth compactly supported functions: the restriction of
`rightDeriv ε ℂ`. A right derivative vanishes near every point outside the support. -/
def bumpDeriv : GlModule n ↥(Bumps ε) :=
  (rightDeriv ε ℂ).restrictTo (Bumps ε) fun _ f hf ↦
    -- Near a point outside the support `f` agrees with the zero functional applied to `f`, so
    -- `rightDeriv_comp_clm` shows that its derivatives vanish there.
    HasCompactSupport.intro hf fun _ hg ↦
      (rightDeriv_comp_clm (f := f) 0 (notMem_tsupport_iff_eventuallyEq.1 hg)).eq_of_nhds

open scoped _root_.Pointwise _root_.NNReal in
/-- Let `A` be a smooth extension of a bump function `α` to all matrices, let `N` be a set in
`U(diag ε)` and let `K = tsupport α * N⁻¹`. If `A` is `L`-Lipschitz on the matrices of `K * N`,
then, for `g` and `g₀` in `N`, the function `y ↦ α (y⁻¹ * g) • F y - α (y⁻¹ * g₀) • F y` is
bounded by `‖F y‖ * L * ‖y⁻¹‖ * ‖g - g₀‖` on `K⁻¹` and vanishes elsewhere. -/
theorem norm_bump_smul_sub_le_indicator (F : USign ε → E) (α : Bumps ε)
    {A : smoothMatrixFunctions n ℂ}
    (hA : smoothMatrixFunctions.restrictU ε ℂ A = α.val.val) {N : Set (USign ε)} {L : ℝ≥0}
    (hL : LipschitzOnWith L A.val
      ((fun x : USign ε ↦ x.val.val) '' (tsupport α.val.val * N⁻¹ * N)))
    (y : USign ε) {g g₀ : USign ε} (hg : g ∈ N) (hg₀ : g₀ ∈ N) :
    ‖α.val.val (y⁻¹ * g) • F y - α.val.val (y⁻¹ * g₀) • F y‖ ≤
      (tsupport α.val.val * N⁻¹)⁻¹.indicator (fun z : USign ε ↦ ‖F z‖ * L * ‖z⁻¹.val.val‖) y *
        ‖g.val.val - g₀.val.val‖ := by
  by_cases hy : y ∈ (tsupport α.val.val * N⁻¹)⁻¹
  · have hα (x : USign ε) : α.val.val x = A.val x.val.val := (congrFun hA x).symm
    have h_mem {x : USign ε} (hx : x ∈ N) : (y⁻¹ * x).val.val ∈
        (fun z : USign ε ↦ z.val.val) '' (tsupport α.val.val * N⁻¹ * N) :=
      mem_image_of_mem _ (mul_mem_mul hy hx)
    calc
      _ = ‖A.val (y⁻¹ * g).val.val - A.val (y⁻¹ * g₀).val.val‖ * ‖F y‖ := by
        rw [← sub_smul, norm_smul, hα, hα]
      _ ≤ L * ‖y⁻¹.val.val * (g.val.val - g₀.val.val)‖ * ‖F y‖ := by
          grw [hL.norm_sub_le (h_mem hg) (h_mem hg₀)]
          simp [mul_sub]
      _ ≤ L * (‖y⁻¹.val.val‖ * ‖g.val.val - g₀.val.val‖) * ‖F y‖ := by grw [norm_mul_le]
      _ = _ := by rw [indicator_of_mem hy]; ring
  · have h_zero {x : USign ε} (hx : x ∈ N) : α.val.val (y⁻¹ * x) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h_supp ↦ hy ?_
      simpa only [mem_inv, mul_inv_cancel_right] using mul_mem_mul h_supp (inv_mem_inv.2 hx)
    rw [indicator_of_notMem hy]
    simp [h_zero hg, h_zero hg₀]

/-- By invariance of the measure, the convolution `smear F` of a bump function `β` at `g` is
`∫ y, β (y⁻¹ * g) • F y`, in which the variable `g` sits in `β`. -/
theorem smear_apply_eq_integral_inv_mul (F : USign ε → E) (hF : Continuous F) (β : Bumps ε)
    (g : USign ε) :
    smear F hF β g = ∫ y : USign ε, β.val.val (y⁻¹ * g) • F y := by
  rw [smear_apply F hF, ← integral_mul_left_eq_self (fun y ↦ β.val.val (y⁻¹ * g) • F y) g]
  simp

open scoped _root_.Pointwise _root_.NNReal _root_.Topology in
/-- If a curve `γ` in `U(diag ε)` has `γ'(t) = γ(t) X`, then, for continuous `F` and a smooth
compactly supported `α`, the convolution `smear F α : g ↦ ∫ y, α y⁻¹ • F (g * y)` along `γ` has at
`t` the derivative `smear F (X α) (γ t)`, where `X α = bumpDeriv X α` is the right derivative. -/
theorem hasDerivAt_smear (F : USign ε → E) (α : Bumps ε) (hF : Continuous F)
    {γ : ℝ → USign ε} {t : ℝ} {X : Matrix n n ℂ}
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s).val.val) ((γ t).val.val * X) t) :
    HasDerivAt (fun s : ℝ ↦ smear F hF α (γ s)) (smear F hF (bumpDeriv X α) (γ t)) t := by
  -- Write the convolution as `∫ y, α (y⁻¹ * g) • F y` and differentiate under the integral sign:
  -- for `γ s` in a compact neighbourhood `N` of `γ t` the integrand vanishes off the compact set
  -- `K⁻¹` and is Lipschitz in `s` at `t`.
  obtain ⟨A, hA⟩ : ∃ A, smoothMatrixFunctions.restrictU ε ℂ A = α.val.val := α.val.property
  obtain ⟨C, hC⟩ := hγ.isBigO_sub.bound
  obtain ⟨N, hN, hN_nhds⟩ := exists_compact_mem_nhds (γ t)
  let K : Set (USign ε) := tsupport α.val.val * N⁻¹
  have hK : IsCompact K := α.property.mul hN.inv
  -- The smooth extension `A` of `α` to all matrices is Lipschitz on the compact set `K * N`.
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0,
      LipschitzOnWith L A.val ((fun x : USign ε ↦ x.val.val) '' (K * N)) :=
    (contDiff_infty.1 A.property 1).locallyLipschitz.locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact ((hK.mul hN).image_of_continuous _)
  let bound : USign ε → ℝ := K⁻¹.indicator fun y : USign ε ↦ ‖F y‖ * L * ‖y⁻¹.val.val‖
  have h_lip (y : USign ε) (s : ℝ)
      (hs : ‖(γ s).val.val - (γ t).val.val‖ ≤ C * ‖s - t‖ ∧ γ s ∈ N) :
      ‖α.val.val (y⁻¹ * γ s) • F y - α.val.val (y⁻¹ * γ t) • F y‖ ≤ bound y * C * ‖s - t‖ := by
    grw [norm_bump_smul_sub_le_indicator F α hA hL y hs.right (mem_of_mem_nhds hN_nhds), hs.left,
      mul_assoc]
    exact indicator_nonneg (fun z _ ↦ by positivity) y
  have h_diff (y : USign ε) : HasDerivAt (fun s : ℝ ↦ α.val.val (y⁻¹ * γ s) • F y)
      ((rightDeriv ε ℂ X α.val).val (y⁻¹ * γ t) • F y) t :=
    (hasDerivAt_curve (γ := fun s ↦ y⁻¹ * γ s) α.val
      (by simp [mul_assoc, hγ.const_mul])).smul_const (F y)
  have h_near : {s : ℝ | ‖(γ s).val.val - (γ t).val.val‖ ≤ C * ‖s - t‖ ∧ γ s ∈ N} ∈ 𝓝 t :=
    hC.and (isClosedEmbedding_U.continuousAt_iff.2 hγ.continuousAt hN_nhds)
  have h_int_t : Integrable fun y : USign ε ↦ α.val.val (y⁻¹ * γ t) • F y := by
    simpa using (integrable_bump_inv_smul (fun y ↦ F (γ t * y)) α).comp_mul_left (γ t)⁻¹
  have h_int_bound : Integrable fun y : USign ε ↦ bound y * C :=
    ((hK.inv.integrableOn _).integrable_indicator hK.inv.measurableSet).mul_const C
  have h_meas_deriv : AEStronglyMeasurable fun y : USign ε ↦
      toSpanSingleton ℝ ((rightDeriv ε ℂ X α.val).val (y⁻¹ * γ t) • F y) :=
    (toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable (by fun_prop)
  obtain ⟨h_int, h_deriv⟩ :=
    hasFDerivAt_integral_of_dominated_loc_of_lip' h_near (by fun_prop) h_int_t h_meas_deriv
      (.of_forall h_lip) h_int_bound (.of_forall h_diff)
  simp only [smear_apply_eq_integral_inv_mul]
  -- `bumpDeriv` is by definition the restriction of `rightDeriv`.
  change HasDerivAt (fun s : ℝ ↦ ∫ y : USign ε, α.val.val (y⁻¹ * γ s) • F y)
    (∫ y : USign ε, (rightDeriv ε ℂ X α.val).val (y⁻¹ * γ t) • F y) t
  simpa [integral_apply h_int] using h_deriv.hasDerivAt

/-- Suppose the convolution `smear F α` of a continuous function `F` with a bump function `α` is
the smooth function `f`. Then for every matrix `X`, the convolution with the right derivative
`bumpDeriv X α` is the right derivative of `f` along `X`. -/
theorem rightDeriv_smear (F : USign ε → E) (hF : Continuous F) {α : Bumps ε} {f : SmoothU ε E}
    (hf : smear F hF α = f.val) (X : Matrix n n ℂ) :
    smear F hF (bumpDeriv X α) = (rightDeriv ε E X f).val := by
  -- For `Y` in the Lie algebra of the group, both sides at `g` are the derivative at `0` of the
  -- same function along `g * expU (t • Y)`; then write `X = Y₁ + I • Y₂`.
  have h_real (Y : unitaryLie (signMatrix ε)) :
      smear F hF (bumpDeriv Y α) = (rightDeriv ε E Y f).val := by
    funext g
    have h_right : HasDerivAt (fun s : ℝ ↦ smear F hF α (g * expU (s • Y)))
        ((rightDeriv ε E Y f).val g) 0 := by
      simpa [hf, -smear_apply] using hasDerivAt_rightDeriv_expU f g Y 0
    simpa [-smear_apply] using (hasDerivAt_smear F α hF (hasDerivAt_expU Y g 0)).unique h_right
  rw [eq_unitaryLiePart_add_I_smul ε X]
  simp [-smear_apply, h_real]

end New.DiscreteSeries

end BumpConvolution

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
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

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### The functions `New.weightMinors w` -/

theorem weightMinors_transpose : weightMinors w xᵀ = weightMinors w x := by simp [weightMinors]

/-- For invertible `x`, the product of principal minors `weightMinors` for the weight `-w` at `x` is
the one for `w` at `x⁻¹`. -/
theorem weightMinors_neg (hx : x.det ≠ 0) (w : n → ℤ) :
    weightMinors (-w) x = weightMinors w x⁻¹ := by
  -- Reindex the levels of `weightMinors (-w) x` by `t ↦ 1 - t`. The set `{i | 1 - t ≤ -w i}` is
  -- the complement of `{i | t ≤ w i}`, so the factors agree level by level by Jacobi's identity:
  -- the minor of `x⁻¹` on a set is the minor of `x` on the complement, divided by `x.det`.
  rw [weightMinors, weightMinors, ← finprod_comp_equiv (.subLeft (1 : ℤ))]
  refine finprod_congr fun t ↦ ?_
  have h_compl : principalMinor x (1 - t ≤ (-w) ·) = principalMinor x (¬t ≤ w ·) := by
    congr
    grind [Pi.neg_apply]
  rw [Equiv.subLeft_apply, h_compl, jacobi_complementary_minor hx, det_nonsing_inv,
    Ring.inverse_eq_inv']
  grind

/-- For invertible x, an integer c ≥ 0 and a set p of indices with w_j ≤ w_i for i in p, j not
in p: adding c to the entries of w on p multiplies m_w(x) = `weightMinors w x` (the product over
the levels t of the principal minors on {i | t ≤ w i}, normalised by det x) by the c-th power of
the principal minor on p. -/
theorem weightMinors_add_ite (hx : x.det ≠ 0) (hc : 0 ≤ c)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i : n ↦ w i + (if p i then c else 0)) x =
      weightMinors w x * principalMinor x p ^ c := by
  -- Let `w m` be the least weight on `p`. The level sets `{i | t ≤ w i + c·[p i]}` of the new
  -- weight are those of `w` for `t ≤ w m`, equal `p` for the `c` levels `w m < t ≤ w m + c`, and
  -- are those of `w` at level `t - c` above.
  by_cases! hp : ∀ i, ¬p i
  · simp [hp, principalMinor_of_forall_not]
  obtain ⟨m, hm, h_min⟩ : ∃ m ∈ ({i | p i} : Finset n), ∀ i ∈ ({i | p i} : Finset n), w m ≤ w i :=
    exists_min_image {i | p i} w (hp.imp (by simp))
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, |w i| ≤ B := Finite.exists_le (|w ·|)
  set w' : n → ℤ := fun i ↦ w i + if p i then c else 0
  have h_middle :
      ∏ t ∈ Ioc (w m) (w m + c), principalMinor x (t ≤ w' ·) = principalMinor x p ^ c := by
    have h_eq (t : ℤ) (ht : t ∈ Ioc (w m) (w m + c)) :
        principalMinor x (t ≤ w' ·) = principalMinor x p := by
      congr
      grind
    simp [prod_eq_pow_card h_eq, ← zpow_natCast, hc]
  have h_rest : ∏ t ∈ Ioc (-B) (B + c) \ Ioc (w m) (w m + c), principalMinor x (t ≤ w' ·) =
      ∏ t ∈ Ioc (-B) B, principalMinor x (t ≤ w ·) := by
    -- Close the gap: shift the levels above `w m + c` down by `c`.
    let down : ℤ → ℤ := fun t ↦ if t ≤ w m then t else t - c
    let up : ℤ → ℤ := fun t ↦ if t ≤ w m then t else t + c
    have h_level (t : ℤ) (ht : t ∈ Ioc (-B) (B + c) \ Ioc (w m) (w m + c)) :
        principalMinor x (t ≤ w' ·) = principalMinor x (down t ≤ w ·) := by
      congr
      grind
    exact prod_nbij' down up (by grind) (by grind) (by grind) (by grind) h_level
  rw [weightMinors_eq_det_zpow_mul_prod hx (-B) (B + c) (by grind),
    weightMinors_eq_det_zpow_mul_prod hx (-B) B (by grind),
    ← prod_sdiff (by grind : Ioc (w m) (w m + c) ⊆ Ioc (-B) (B + c)), h_rest, h_middle, mul_assoc]

/-! ### Invertible triangular matrices -/

/-- A matrix that is block triangular for an injective `o` (so with blocks of size one) has as
determinant the product of its diagonal entries. -/
theorem DiscreteSeries.det_eq_prod_diag_of_blockTriangular (ho : o.Injective)
    (h_tri : b.BlockTriangular o) : b.det = ∏ i : n, b i i := by
  -- order the indices by the injective `o`; then block triangular means upper triangular
  let _ : LinearOrder n := LinearOrder.lift' o ho
  exact det_of_isUpperTriangular h_tri

theorem IsBorelMatrix.mul (hb : IsBorelMatrix o b) (hb' : IsBorelMatrix o b') :
    IsBorelMatrix o (b * b') := ⟨hb.1.mul hb'.1, by simp [hb.2, hb'.2]⟩

theorem IsBorelMatrix.inv (hb : IsBorelMatrix o b) : IsBorelMatrix o b⁻¹ := by
  let _ : Invertible b := b.invertibleOfIsUnitDet hb.2.isUnit
  exact ⟨blockTriangular_inv_of_blockTriangular hb.1, by simp [hb.2]⟩

theorem IsBorelMatrix.diag_ne_zero (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b i i ≠ 0 :=
  prod_ne_zero_iff.1 ((det_eq_prod_diag_of_blockTriangular ho hb.1).symm.trans_ne hb.2) i
    (mem_univ i)

/-- For injective `o`, diagonal entries of matrices with `New.IsBorelMatrix o` multiply. -/
theorem IsBorelMatrix.mul_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (i : n) : (b * b') i i = b i i * b' i i :=
  Fintype.sum_eq_single i (by grind [IsBorelMatrix, BlockTriangular])

theorem IsBorelMatrix.inv_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b⁻¹ i i = (b i i)⁻¹ := by
  -- Compare diagonal entries in `b⁻¹ * b = 1`.
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← mul_apply_diag ho hb.inv hb, nonsing_inv_mul _ hb.2.isUnit, one_apply_eq]

end New

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

section FischerInequality

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Fin _root_.Matrix.Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fischer's inequality: for a positive semidefinite complex matrix z in 2×2 block form,
|det z| ≤ |det z₁₁| · |det z₂₂|, with z₁₁, z₂₂ the diagonal blocks. -/
theorem New.fischer_det_inequality {m : Type*} [Fintype m] [DecidableEq m]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  -- Write `z = (A B; Bᴴ D)` and put `Θ = (A 2B; 0 D)`, so that `Θ + Θᴴ = z + z`. The
  -- Ostrowski–Taussky inequality bounds `‖det (z + z)‖` by `2 ^ card * ‖det A‖ * ‖det D‖`, and
  -- the factor `2 ^ card` cancels against `det (z + z) = 2 ^ card * det z`.
  let Θ := fromBlocks z.toBlocks₁₁ (z.toBlocks₁₂ + z.toBlocks₁₂) 0 z.toBlocks₂₂
  have hΘ_add : Θ + Θᴴ = z + z := by
    ext (i | i) (j | j) <;> simp [Θ, hz.1.apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  have h_bound : ‖(z + z).det‖ ≤ 2 ^ Fintype.card (m ⊕ n) * ‖Θ.det‖ :=
    ostrowski_taussky (hz.add hz) (by simp [hΘ_add, PosSemidef.zero])
  simpa [← two_smul ℂ z, Θ] using h_bound

/-- **Fischer's inequality.** Let `z` be positive semidefinite and let the index set `r` be the
disjoint union of `p` and `q`. Then the principal minor of `z` on `r` has norm at most the product
of the norms of the principal minors on `p` and `q`. -/
theorem New.fischer_inequality {z : Matrix n n ℂ} (hz : z.PosSemidef) (p q : n → Prop)
    {r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h_disj : ∀ i : n, p i → ¬q i) (h_union : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖ := by
  -- Reindex `r` as the disjoint union of `p` and `q`; the two diagonal blocks are then the
  -- principal submatrices on `p` and on `q`.
  let σ : {i // r i} ≃ {i // p i} ⊕ {i // q i} :=
    (Equiv.subtypeEquivRight h_union).trans (subtypeOrEquiv p q (by tauto))
  have h_reindexed : (reindex σ σ (z.toSquareBlockProp r)).PosSemidef := hz.submatrix _
  rw [principalMinor, ← det_reindex_self σ]
  exact fischer_det_inequality h_reindexed

end FischerInequality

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

/-- The elements of a set of `k` indices (`S : Set.powersetCard I k`) in increasing order. -/
abbrev enumSubset [LinearOrder I] (S : Set.powersetCard I k) : Fin k → I := ofFinEmbEquiv.symm S

/-- The value of an alternating form `f` in `k` vectors at the columns of `X` is the sum over the
`k`-sets `S` of rows (listed in increasing order by `enumSubset S`) of the minor of `X` on `S` times
the value of `f` at the basis vectors of `S`. -/
lemma alternatingMap_eq_sum_minors [Fintype I] [LinearOrder I]
    (f : (I → R) [⋀^Fin k]→ₗ[R] R) (X : Matrix I (Fin k) R) :
    f (fun a : Fin k ↦ X.col a) = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * f fun a : Fin k ↦ Pi.single (enumSubset S a) 1 := by
  -- Apply the linear map `φ` induced by `f` to the exterior product `v` of the columns, expanded
  -- in the standard basis of the exterior power.
  let φ : ⋀[R]^k (I → R) →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv f
  let v : ⋀[R]^k (I → R) := exteriorPower.ιMulti R k fun a ↦ X.col a
  let B : Module.Basis (Set.powersetCard I k) R (⋀[R]^k (I → R)) :=
    (Pi.basisFun R I).exteriorPower k
  have h_coord (S : Set.powersetCard I k) : B.repr v S = (X.submatrix (enumSubset S) id).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      ← det_transpose (X.submatrix _ _)]
    simp [submatrix, transpose]
  have h_value (S : Set.powersetCard I k) : φ (B S) = f fun a ↦ Pi.single (enumSubset S a) 1 := by
    simp [φ, B, exteriorPower.ιMulti_family, Function.comp_def]
  calc f (fun a ↦ X.col a) = φ v := (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f _).symm
    _ = φ (∑ S, B.repr v S • B S) := by rw [B.sum_repr]
    _ = _ := by simp [h_coord, h_value]

/-- The Cauchy–Binet formula: the determinant of `A * X`, with `k` rows in `A` and `k` columns in
`X`, is the sum over the `k`-sets `S` of inner indices (listed in increasing order by
`enumSubset S`) of the products of the minors of `X` and `A` on `S`. -/
theorem det_mul_eq_sum_minors [Fintype I] [LinearOrder I] (A : Matrix (Fin k) I R)
    (X : Matrix I (Fin k) R) :
    (A * X).det = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * (A.submatrix id (enumSubset S)).det := by
  let f : (I → R) [⋀^Fin k]→ₗ[R] R := detRowAlternating.compLinearMap A.mulVecLin
  have h_det : (A * X).det = f fun a ↦ X.col a := (det_transpose (A * X)).symm
  have h_minor (S : Set.powersetCard I k) :
      f (fun a ↦ Pi.single (enumSubset S a) 1) = (A.submatrix id (enumSubset S)).det := by
    rw [← det_transpose]
    exact congrArg det (by ext; simp)
  simp_rw [h_det, alternatingMap_eq_sum_minors, h_minor]

end New

end MinorExpansions
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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

section MaximalCompact

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.DiscreteSeries _root_.NormedSpace _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

theorem DiscreteSeries.diagonal_mem_blockDiagAlg (d : n → ℂ) : diagonal d ∈ blockDiagAlg ε :=
  mem_blockDiagAlg_iff_commute.mpr (commute_diagonal _ d)

attribute [local simp] _root_.GRHReadable.New.mem_blockDiagAlg
/-- If `J` is an involution and `A` preserves the form of `J`, that is `Aᴴ * J * A = J`, then `A` is
unitary exactly when it commutes with `J`. -/
theorem conjTranspose_mul_self_eq_one_iff_commute {J A : Matrix n n ℂ} (h_invol : J * J = 1)
    (h_form : Aᴴ * J * A = J) : Aᴴ * A = 1 ↔ Commute J A := by
  constructor
  · intro h_left
    calc J * A = A * Aᴴ * (J * A) := by rw [mul_eq_one_comm.mp h_left, Matrix.one_mul]
      _ = A * (Aᴴ * J * A) := by simp only [Matrix.mul_assoc]
      _ = A * J := by rw [h_form]
  · intro h_comm
    calc Aᴴ * A = Aᴴ * (A * J) * J := by simp only [Matrix.mul_assoc, h_invol, Matrix.mul_one]
      _ = Aᴴ * J * A * J := by rw [← h_comm.eq, ← Matrix.mul_assoc]
      _ = 1 := by rw [h_form, h_invol]

/-- An element `g` of `U(diag ε)` lies in the subgroup `New.maxCompactU ε` of unitary matrices
exactly when it is block diagonal, that is, commutes with `signMatrix ε`. -/
theorem mem_maxCompactU {g : U (signMatrix ε)} :
    g ∈ maxCompactU ε ↔ (g : Matrix n n ℂ) ∈ blockDiagAlg ε := by
  rw [maxCompactU, Subgroup.mem_subgroupOf, mem_U, Matrix.mul_one, mem_blockDiagAlg_iff_commute]
  exact conjTranspose_mul_self_eq_one_iff_commute (signMatrix_mul_self ε) (mem_U.mp g.property)

/-- For a tuple `t` of complex numbers of modulus one, the diagonal matrix `diag(t)` as an element
of the compact group `U(diag ε) ∩ U(n)`. -/
noncomputable abbrev diagTorusK (t : n → Circle) : maxCompactU ε :=
  (⟨diagTorus ε t, mem_maxCompactU.mpr (diagonal_mem_blockDiagAlg _)⟩ : maxCompactU ε)


/-! ### Products with a block diagonal matrix -/

end MaximalCompact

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


/-- Let `o` be injective and `w` dominant within each block of `ε` (`New.IsKDominant ε o w`:
`w j ≤ w i` whenever `ε i = ε j` and `o i < o j`). Here `weightMinors w g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, divided by `det g` when `t ≤ 0`.
Right multiplication of an invertible `x` by an invertible block diagonal `b`, upper triangular for
`o` (`New.IsBorelMatrix o b`), multiplies `weightMinors w x` by
`diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsKDominant.weightMinors_mul_borel (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix o b) :
    weightMinors w (x * b) = weightMinors w x * diagChar w b := by
  -- `b` lies in `blockDiagAlg ε` and is triangular for `o`, so `b i j = 0` whenever `w i < w j`.
  have h_block (i j : n) (hij : w i < w j) : b i j = 0 := by
    by_cases h_sign : ε i = ε j
    · rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
      · exact absurd hij (hw i j h_sign h_lt).not_gt
      · simp [ho h_eq] at hij
      · exact hb_borel.left h_gt
    · exact mem_blockDiagAlg.mp hb i j h_sign
  -- The minors in `weightMinors w` are therefore multiplicative, and those of the triangular matrix
  -- `b` are those of its diagonal part `d`. So `x * b` has the same minors as `d * x`, for which
  -- `weightMinors_diagonal_mul` gives the character.
  let d : Matrix n n ℂ := diagonal fun i : n ↦ b i i
  have h_minor (t : ℤ) :
      principalMinor (x * b) (t ≤ w ·) = principalMinor (d * x) (t ≤ w ·) := by
    have h_zero (i j k : n) (_ : t ≤ w i) (hj : ¬t ≤ w j) (hk : t ≤ w k) :
        x i j = 0 ∨ b j k = 0 := Or.inr (h_block j k (by omega))
    have h_zero_diag (i j k : n) (hi : t ≤ w i) (hj : ¬t ≤ w j) (_ : t ≤ w k) :
        d i j = 0 ∨ x j k = 0 := Or.inl (diagonal_apply_ne _ (by grind))
    have h_det : principalMinor b (t ≤ w ·) = principalMinor d (t ≤ w ·) := by
      simp [d, principalMinor, toSquareBlockProp, toBlock, submatrix_diagonal,
        det_eq_prod_diag_of_blockTriangular _ hb_borel.left.submatrix, ho]
    rw [principalMinor_mul h_zero, principalMinor_mul h_zero_diag, h_det, mul_comm]
  have h_diag : weightMinors w (x * b) = weightMinors w (d * x) := by
    simp [weightMinors, h_minor, d, det_eq_prod_diag_of_blockTriangular ho hb_borel.left, mul_comm]
  rw [h_diag, weightMinors_diagonal_mul hx (hb_borel.diag_ne_zero ho), mul_comm, diagChar]

/-- Let `o` be injective and `w` dominant within each block of `ε` for `o`, not `-o`
(`New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`). Left multiplication of
an invertible `x` by an invertible block diagonal `b`, lower triangular for `o`
(`New.IsBorelMatrix (-o) b`), multiplies the product of principal minors `weightMinors w` by
`diagChar w b = ∏ i, b i i ^ w i`. -/
lemma IsKDominant.weightMinors_oppBorel_mul (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix (-o) b) :
    weightMinors w (b * x) = diagChar w b * weightMinors w x := by
  -- Transpose: `bᵀ` lies in `blockDiagAlg ε` and is triangular for `o`, so
  -- `IsKDominant.weightMinors_mul_borel` applies.
  have hb_mem : bᵀ ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.mpr fun i j h_sign ↦ mem_blockDiagAlg.mp hb j i h_sign.symm
  have hb_tri : IsBorelMatrix o bᵀ :=
    ⟨fun i j hij ↦ hb_borel.left (neg_lt_neg hij), (det_transpose b).trans_ne hb_borel.right⟩
  have h_mul : weightMinors w (xᵀ * bᵀ) = weightMinors w xᵀ * diagChar w bᵀ :=
    hw.weightMinors_mul_borel ho ((det_transpose x).trans_ne hx) hb_mem hb_tri
  simpa [← transpose_mul, weightMinors_transpose, diagChar, mul_comm] using h_mul

end MinorEquivariance

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PolarDecomposition
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one

This file collects four topics of linear algebra. The first is a Gram–Schmidt process
whose change of basis is block triangular for a weight on the columns. The second concerns tight
frames of `ℂ^Φ` made of vectors of the lattice `𝔞₀` attached to a CM field. The third is the polar
decomposition in the unitary group of a diagonal sign form, with properties of accretive matrices.
The last gives a condition under which a Hermitian form takes the value `1` on a subspace.

## Main definitions and results

* `New.exists_orthonormal_mul`: the columns of a complex matrix with a left inverse
  (`New.HasLeftInv`) become orthonormal after right multiplication by an invertible matrix `b` that
  is block triangular for a given weight `wt` on the columns: `b i j = 0` whenever `wt j < wt i`.
* `New.IsTightFrame`: vectors of `𝔞₀`, with multiplicities, that form a tight frame of `ℂ^Φ`.
* `New.exists_polar`: `g = k * z` with `k` unitary and `z` positive definite and an exponential.
* `New.isAccretive_blockDiagPart_inv_mul`: the block diagonal part of `g` is invertible and
  `(blockDiagPart ε g)⁻¹ * g` is accretive.
* `New.exists_mem_dotProduct_mulVec_eq_one`: a Hermitian form on `ℂ^m` that is not negative
  semidefinite on a subspace takes the value `1` on that subspace.

Notions from other files:
* `New.signMatrix ε`: the diagonal matrix of the signs `ε`; `New.USign ε` is its unitary group, the
  invertible complex matrices `g` with `gᴴ * signMatrix ε * g = signMatrix ε`.
* `New.unitaryLie J`: the Lie algebra of this group for `J = signMatrix ε`: the real vector space
  of complex matrices `X` with `Xᴴ * J + J * X = 0`; `New.expU X` is `exp X` in the group.
* `Matrix.IsAccretive z`: the matrix `z + zᴴ` is positive definite.
* `New.WeilData E`: data on a CM field `E`; only its finite idele `α` is used here.
-/

/-! ## Gram–Schmidt with a block triangular change of basis -/

section GramSchmidt

open _root_.GRHReadable.Matrix _root_.Matrix _root_.InnerProductSpace

/-- Gram–Schmidt: if the complex n × k matrix X has a left inverse and wt is a weight on its
columns with values in a linear order, then there is an invertible matrix b, block upper triangular
for wt, such that the columns of X b are orthonormal. -/
lemma New.exists_orthonormal_mul {n k α : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [LinearOrder α] (wt : k → α) {X : Matrix n k ℂ} (hX : HasLeftInv X) :
    ∃ b : GL k ℂ, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  -- Run Gram–Schmidt on the standard basis of `ℂ^k` for the inner product `⟪X u, X v⟫`, with the
  -- basis vectors ordered by increasing weight. The resulting vectors are the columns of `b`.
  obtain ⟨L, hL⟩ : ∃ L : Matrix k n ℂ, L * X = 1 := hX
  let B : Module.Basis k ℂ (EuclideanSpace ℂ k) := PiLp.basisFun 2 ℂ k
  -- A linear order on `k` refining `wt`: ties are broken by a fixed embedding into the cardinals.
  let order : LinearOrder k :=
    .lift' (fun i : k ↦ toLex (wt i, embeddingToCardinal i)) (fun _ _ _ ↦ by simp_all)
  let finiteOrder : LocallyFiniteOrderBot k := (monoEquivOfFin k rfl).symm.locallyFiniteOrderBot
  -- `X` is injective as it has a left inverse, so the norm and inner product pull back along it.
  have hX_inj : Function.Injective X.toEuclideanLin := Function.LeftInverse.injective
    (g := fun v : EuclideanSpace ℂ n ↦ WithLp.toLp 2 (L *ᵥ v.ofLp)) fun v ↦ by simp [hL]
  let pulledNorm : NormedAddCommGroup (EuclideanSpace ℂ k) := .induced _ _ X.toEuclideanLin hX_inj
  -- No type is written: it would refer to the standard norm instead of `pulledNorm`.
  let pulledInner := induced X.toEuclideanLin
  let G : Matrix k k ℂ := of fun i j ↦ gramSchmidtNormed ℂ B j i
  -- Both entries pair a column of `X * G` with a conjugated column; only the order differs.
  have h_gram : (X * G)ᴴ * (X * G) = gram ℂ (gramSchmidtNormed ℂ B) :=
    Matrix.ext fun _ _ ↦ dotProduct_comm _ _
  have h_orth : (X * G)ᴴ * (X * G) = 1 :=
    h_gram.trans (gram_eq_one_iff_orthonormal.2 (gramSchmidtNormed_orthonormal B.linearIndependent))
  -- If `wt j < wt i` then `j < i` in the refined order, so coordinate `i` of vector `j` vanishes.
  have h_tri : G.BlockTriangular wt := by
    intro i j hij
    have h_lt : j < i := Prod.Lex.toLex_lt_toLex.2 (Or.inl hij)
    have h_zero : gramSchmidt ℂ B j i = 0 := gramSchmidt_triangular h_lt B
    simp [G, gramSchmidtNormed, h_zero]
  -- `(X * G)ᴴ * X` is a left inverse of the square matrix `G`, so `G` is invertible.
  have h_inv : (X * G)ᴴ * X * G = 1 := by rw [Matrix.mul_assoc, h_orth]
  exact ⟨(Units.mkOfMulEqOne _ G h_inv)⁻¹, h_tri, h_orth⟩

end GramSchmidt

/-!
## Tight frames in the lattice 𝔞₀

For a CM field `E` with CM type `Φ` (`New.CMType`) and the finite idele `α` of `New.WeilData`,
`𝔞₀ = E ∩ α Ô` is a lattice in `ℂ^Φ`; `New.Ô` is the ring of integral finite adeles.
-/

/-! ## Polar decomposition in U(p,q) and accretive matrices -/

section PolarDecomposition

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.MatrixOrder _root_.CFC _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.New.U

variable {n : Type _} [Fintype n] [DecidableEq n]

/-- Polar decomposition in `USign ε = U(diag ε)`, the unitary group of the diagonal form with signs
ε: every g is kz with k in `maxCompactU ε`, the subgroup of unitary matrices, and z positive
definite and in the range of `expU`, the exponential map on the Lie algebra of the group. -/
theorem New.exists_polar {ε : n → ℤˣ} (g : USign ε) :
    ∃ (k : maxCompactU ε) (z : USign ε), z.val.val.PosDef ∧ g = k * z ∧ z ∈ Set.range expU := by
  -- Put `P = gᴴ g`, `L = log P`, `J = signMatrix ε`. The map `X ↦ -J⁻¹ Xᴴ J` fixes `L`, as
  -- `x ↦ (J⁻¹ xᴴ J)⁻¹` fixes `P`; so `L` is in the Lie algebra. Take `z = exp (L / 2)` and
  -- `k = g z⁻¹`.
  let P : Matrix n n ℂ := g.val.valᴴ * g.val.val
  let L : Matrix n n ℂ := log P
  have exp_L : NormedSpace.exp L = P := exp_log P ⟨star_mul_self_nonneg _, by simp [P]⟩
  have L_herm : Lᴴ = L := IsSelfAdjoint.log
  have J_inv : (signMatrix ε)⁻¹ = signMatrix ε := inv_eq_left_inv IsHermitianInvolution.mul_self
  -- `g⁻¹ = J gᴴ J` and `J² = 1` give `(J⁻¹ P J)⁻¹ = P`.
  have P_fixed : ((signMatrix ε)⁻¹ * Pᴴ * signMatrix ε)⁻¹ = P := by
    simp [P, J_inv, ← conjTranspose_nonsing_inv, isHermitian.eq, Matrix.mul_inv_rev,
      inv_coe_eq_mul_conjTranspose_mul,
      ← mul_assoc (signMatrix ε) (signMatrix ε), IsHermitianInvolution.mul_self, mul_assoc]
  have L_fixed : -((signMatrix ε)⁻¹ * Lᴴ * signMatrix ε) = L := by
    -- The left side is hermitian, hence the logarithm of its exponential.
    have h_selfAdjoint : IsSelfAdjoint (-((signMatrix ε)⁻¹ * Lᴴ * signMatrix ε)) := by
      simp [J_inv, star, IsSelfAdjoint, isHermitian.eq, L_herm, mul_assoc]
    rw [← log_exp _ h_selfAdjoint, exp_neg, exp_conj' _ _ isUnit, exp_conjTranspose, exp_L, P_fixed]
  have L_mem : Lᴴ * signMatrix ε + signMatrix ε * L = 0 := by
    nth_rw 2 [← L_fixed]
    simp [IsHermitianInvolution.det_ne_zero, mul_assoc]
  let z : USign ε := expU ((⅟2 : ℝ) • (⟨L, L_mem⟩ : unitaryLie (signMatrix ε)))
  have z_pos : z.val.val.PosDef :=
    (z.val.isStrictlyPositive_of_le (show 0 ≤ z.val.val by cfc_tac)).posDef
  -- `invOf_eq_inv` is excluded so that `⅟2 • L + ⅟2 • L` simplifies to `L`.
  have z_sq : z.val.val * z.val.val = P := by
    simp [z, ← exp_add_of_commute, -invOf_eq_inv, exp_L]
  -- `z² = gᴴ g` and `z` is hermitian, so `g z⁻¹` is unitary.
  have g_adj : g.val.valᴴ = z * z * g⁻¹ := by simp [z_sq, P]
  have k_mem : g * z⁻¹ ∈ maxCompactU ε :=
    mem_U.2 (by simp [z_pos.inv.isHermitian.eq, g_adj, mul_assoc])
  exact ⟨⟨g * z⁻¹, k_mem⟩, z, z_pos, by simp, Set.mem_range_self _⟩

end PolarDecomposition

/-! ## Hermitian forms that represent one -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on adelic unitary groups, the Petersson product and rapid decay

This file studies functions on the adelic unitary group G = G_∞ × G_f of a hermitian space V over E
with signs s. Here Γ = `V.Γ` is its group of rational points, and `V.quotMeasure` is the measure for
integrals over Γ\G. The forms of type e (see `New.Space.IsForm` below) make up an inner product
space under the Petersson product and carry an action of G_f. The height `New.Space.height` is the
inverse of the first minimum `New.Space.firstMinimum`, cut off at `1`. Moderate growth and rapid
decay are measured against the height, and the rapidly decaying automorphic functions form a
subrepresentation. When Γ is cocompact, in particular when all signs of V are equal, every
automorphic function has rapid decay.

## Main definitions and results

* `New.Space.IsAutomorphic`: continuous, left Γ-invariant functions with a level.
* `New.Space.IsForm`: bounded automorphic functions that are fixed by convolution with a kernel e if
  e is integrable (for e not integrable this condition is empty). A form is bounded and measurable
  (`IsBoundedMeasurable`, which follows from bounded and continuous), hence lies in L²(Γ\G).
* `New.Space.Form`: the space of these forms, an inner product space under the Petersson product
  `New.Space.petersson`, with the action `New.Space.formRep` of G_f.
* `New.Space.rapidFunctions`: the automorphic functions of rapid decay form a subrepresentation.
* `New.Space.isRapid_of_isCocompact`: continuous Γ-invariant functions are rapid when Γ is
  cocompact.
* `New.Space.IsAutomorphic.mem_rapidFunctions`: automorphic functions are rapid when all signs are
  equal.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Γ`: for a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational
  unitary group.
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.IsModerate`, `New.Space.IsRapid`: |F| ≤ C·ht^B for some C and B; |F|·ht^B is bounded
  for every B.

## Relation to the literature

Known result: automorphic forms on unitary groups and their rapid decay. Cusp forms are treated in
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

noncomputable section

/-!
## Automorphic functions, automorphic forms and the Petersson product

* `New.typeKernel`, `New.realConv`: the product kernel on G_∞ of given parameters, and right
  convolution over G_∞.
* `New.ThetaKernel`: the data of a kernel on the product of two groups that is invariant under the
  rational points; it is used for theta lifts of forms.
-/

section Defs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Submodule

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) (e : GInf E s → ℂ) (F F' : G E s → ℂ)

/-- Right convolution over the real points: R(k)F(g) = ∫_{G_∞} k(x) F(gx) dx, for k on G_∞ and F
on G. -/
def realConv (k : GInf E s → ℂ) (F : G E s → ℂ) (g : G E s) : ℂ :=
  ∫ x : GInf E s, k x * F (g * (x, 1))

/-- A theta kernel (g, h, φ) ↦ θ(ω(g, h) φ) for the spaces S and T: an action ω of the product of
their groups on a normed space X and a functional θ on X, such that ω is jointly continuous and the
kernel is left invariant under Γ_S × Γ_T. -/
structure ThetaKernel {n' : Type} [Fintype n'] [DecidableEq n'] {t : n' → ℤˣ}
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Space E n s) (T : Space E n' t) where
  /-- The action of the product of the groups of S and T on X by continuous linear maps. -/
  ω : G E s × G E t →* X →L[ℂ] X
  /-- The linear functional θ on X. -/
  θ : X →L[ℂ] ℂ
  /-- The action `(p, φ) ↦ ω p φ` is jointly continuous. -/
  continuous : Continuous ↿(ω · ·)
  /-- The kernel is invariant under left multiplication by rational points of both groups. -/
  rat_mul {γ : G E s} {γ' : G E t} :
      γ ∈ S.Γ → γ' ∈ T.Γ →
      ∀ (g : G E s) (k : G E t) (φ : X), θ (ω (γ * g, γ' * k) φ) = θ (ω (g, k) φ)

attribute [fun_prop] ThetaKernel.continuous

namespace Space

/-- F on G is automorphic: continuous, left Γ-invariant, and right invariant under some open
subgroup of G_f. -/
structure IsAutomorphic where
  /-- `F` is continuous. -/
  continuous : Continuous F
  /-- `F` is invariant under left multiplication by rational points. -/
  rat_mul : V.Γ.FixesLeft F
  /-- `F` has a level: it is right invariant under an open subgroup of the finite points. -/
  exists_level : ∃ K : OpenSubgroup (Gf E n), HasLevel F K

/-- F is a form of type e, for a function e on G_∞: F is automorphic, bounded, and fixed by right
convolution with e if e is integrable. For e not integrable the last condition is empty, so that
every bounded automorphic function is then a form of type e. The forms of parameter λ are those of
type e_λ = `New.typeKernel l s`, with l = 2λ. -/
structure IsForm extends V.IsAutomorphic F where
  /-- `F` is bounded. -/
  bounded : ∃ C : ℝ, ∀ g : G E s, ‖F g‖ ≤ C
  /-- If `e` is integrable, right convolution with `e` over the real points fixes `F`. -/
  realConv_eq : Integrable e → realConv e F = F

end Space

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

/-! ## Rapid decay on definite spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.TorsionValues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of values of sections at torsion points

The file defines the value `torsionValue` at a point of a function with a degree `n` (the function
value times an exponential factor that depends on `n`), which is used for sections at torsion
points, and the property `HasIntegralValues`. For a prime `d ≡ 7 (mod 8)` the file shows that `a₁`
is integral, that `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points, and that monomials in `θ`, `σ²`
and the section `translatedYThetaCube` have integral torsion values. Here `translatedYThetaCube` is
`y θ³`, where `y` is the coordinate `translatedY` in the cubic `y² + a₁ x y = x³ + x`.

Notions from other files:
* `CMLattice d`: a lattice `Λ` with a point `t` of order two in `ℂ / Λ` and a coefficient `a₁` of
  its cubic. For `d ≠ 0` the lattice has complex multiplication by the integers of `ℚ(√-d)`.
* `σ` and `θ`: the sigma function of `Λ`, normalised so that twisted translation by a period
  multiplies it by a sign, and the theta function that vanishes exactly on `-t + Λ`.
* `twistedTranslate n v G`: the translate of a function `G` by `v`, multiplied by the exponential
  factor of `n` times the Hermitian form `H(l, z) = (π / area Λ) l̄ z`.
* `ιₚ`: the fixed embedding of `ℂ` into `ℂ_p` (`PadicPlace p`); integral means of norm at most `1`,
  that is, lying in `valRingCp p`, the set of elements of `ℂ_p` of norm at most `1`.

## Main definitions and results

* `New.CMLattice.torsionValue`, `New.CMLattice.HasIntegralValues`: the torsion value `G[u]` and the
  property that all of these are integral at torsion points.
* `New.CMLattice.norm_a₁_le_one`: `a₁` is integral, because `a₁ ^ 4 - 64` is a unit.
* `New.CMLattice.torsionValue_mul`, `New.CMLattice.torsionValue_comp_isogeny`,
  `New.CMLattice.torsionValue_twistedTranslate`: the rules for products, pull-backs and translates.
* `New.CMLattice.max_norm_torsionValue`: `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points.
* `New.CMLattice.hasIntegralValues_monomialSection`: monomials have integral torsion values.

## Relation to the literature

Known result: the Weber invariants of discriminant `-d` with `d ≡ 7 mod 8` are integral. Source:
Birch, *Weber's class invariants*.

Known result: the integrality of Siegel functions at torsion points. Source: Kubert and Lang,
*Modular Units*.
-/

/-! ## Integrality of the coefficient `a₁` -/

/-!
## Torsion values and their norms

The proof of `max_norm_torsionValue` rests on three facts: doubling raises the norm of the nonzero
pair `(θ[u]², σ[u]²)` to the fourth power, this norm depends only on `u` modulo `Λ`, and modulo
`Λ` the orbit of a torsion point under doubling is finite.
-/

section TorsionValues

open _root_.Complex _root_.ComplexConjugate
open scoped _root_.Real

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

lemma IsTorsion.of_mem {C : CMLattice d} {u : ℂ} (hu : u ∈ C.Λ) : C.IsTorsion u :=
  ⟨1, one_ne_zero, by simpa⟩

end New.CMLattice

end TorsionValues
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors

The group is `New.USign ε = U(diag ε)` with compact subgroup `New.maxCompactU ε = U(diag ε) ∩ U(n)`.
Every element of the compact subgroup is an exponential, and every element of the group is a product
of two exponentials, so each element is joined to `1` by an analytic path in the group. A function
`F` on a product of copies of this group is holomorphic of weight `u` for the order `o`
(`New.IsHolOfWeight ε o u F ε'`) if it extends analytically to products `h * b` of tuples by
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here each `b τ` is triangular for `o`, and `h τ`,
`b τ` are block diagonal for `ε'` (no condition for `ε' = 1`). For injective `o`, products of
principal minors `New.weightMinors` of dominant weights (`weightMinors l g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`) and
coefficients of highest vectors are such functions. For dominant weights the file computes their
weighted means over circles and, for a single copy of the group, their integrals against
`conj (weightMinors w)` over `New.maxCompactU ε`.

## Main definitions and results

* `New.exists_expU_eq_maxCompactU`: an element of the compact subgroup
  `New.maxCompactU ε = U(diag ε) ∩ U(n)` is the exponential of a block diagonal element of the Lie
  algebra (take the logarithm by the functional calculus).
* `New.exists_eq_expU_mul_expU`: every element of the group is a product of two exponentials, by the
  polar decomposition `New.exists_polar`.
* `New.isHolOfWeight_weightMinors`, `New.HCParam.IsKHighest.isHolOfWeight_coeffMap`: products of
  principal minors `New.weightMinors` and coefficients of highest vectors are holomorphic of a
  weight (`New.IsHolOfWeight`).
* `New.IsHolOfWeight.integral_mul_conj_weightMinors`: the integral of `F` against
  `conj (weightMinors w)` over the compact group `New.maxCompactU ε`.

Notions from other files:
* `New.unitaryLie J`, `New.expU`: the Lie algebra of U(J), made of the matrices `X` with
  `Xᴴ J + J X = 0`, and its exponential map to U(J).
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε` (`New.signMatrix ε`), that is the
  block diagonal matrices for the signs `ε`.
* `New.IsBorelMatrix o b`: `b` is invertible and `b i j = 0` whenever `o j < o i`.
* `New.diagChar w b`: the product `∏ i, b i i ^ w i` of powers of the diagonal entries.
* `New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`.

## Relation to the literature

Known result: the coefficient of the highest vector of a holomorphic discrete series representation
and its reproducing property. Here the setting is powers of U(p,q), using functions on the group
that extend holomorphically to the group times a Borel subgroup instead of the bounded domain.
Source: Harish-Chandra, Representations of semisimple Lie groups IV-VI, Amer. J. Math. 77 (1955), 78
(1956); A. Knapp (1986); A. Koranyi, A simplified approach to the holomorphic discrete series, arXiv
2312.16350.
-/

/-! ## Exponentials in U(diag ε) and its maximal compact subgroup -/

section ExpSurjective

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Matrix.Norms.L2Operator _root_.spectrum

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- Every `k` in `K = U(diag ε) ∩ U(n)` is `exp X` for some `X` in the Lie algebra of `U(diag ε)`
that commutes with `diag ε`. -/
theorem New.exists_expU_eq_maxCompactU (k : maxCompactU ε) :
    ∃ X : unitaryLie (signMatrix ε),
      expU X = (k : USign ε) ∧ (X : Matrix n n ℂ) ∈ blockDiagAlg ε := by
  -- A unitary matrix is the exponential of its logarithm `cfc (arg · * I) k`; the logarithm is
  -- skew-Hermitian and, like `k`, commutes with `signMatrix ε`.
  let A : Matrix n n ℂ := (k : USign ε)
  let L : Matrix n n ℂ := cfc (fun z : ℂ ↦ z.arg * I) A
  have h_unitary : A ∈ unitaryGroup n ℂ := U_one_mem_unitaryGroup ⟨_, k.property⟩
  have h_comm : Commute A (signMatrix ε) :=
    (DiscreteSeries.mem_blockDiagAlg_iff_commute.1 (mem_maxCompactU.1 k.property)).symm
  have h_log_comm : Commute L (signMatrix ε) :=
    h_comm.cfc ((isStarNormal_of_mem_unitary h_unitary).commute_star_left h_comm) _
  have h_skew : Lᴴ = -L := by simp [L, ← star_eq_conjTranspose, ← cfc_star, cfc_neg]
  have h_lie : L ∈ unitaryLie (signMatrix ε) := by simp [unitaryLie, h_skew, h_log_comm.eq]
  -- the spectrum lies on the unit circle, where `exp (arg z * I) = z`
  have h_exp : ∀ z ∈ spectrum ℂ A, cexp (z.arg * I) = z := fun z hz ↦ by
    have h_norm : ‖z‖ = 1 := by simpa using subset_circle_of_unitary h_unitary hz
    simpa [h_norm] using norm_mul_exp_arg_mul_I z
  have h_exp_log : NormedSpace.exp L = A := by
    rw [← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' (hf := (finite_spectrum A).continuousOn _) cexp, cfc_congr h_exp, cfc_id' ℂ A]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext h_exp_log),
    DiscreteSeries.mem_blockDiagAlg_iff_commute.2 h_log_comm.symm⟩

/-- Every element of `U(diag ε)` is a product of two exponentials. -/
theorem New.exists_eq_expU_mul_expU (g : USign ε) :
    ∃ X Y : unitaryLie (signMatrix ε), g = expU X * expU Y := by
  -- in the polar decomposition `g = k * expU Y` the factor `k` is an exponential too
  obtain ⟨k, z, -, g_eq, Y, exp_Y⟩ := exists_polar g
  obtain ⟨X, exp_X, -⟩ := exists_expU_eq_maxCompactU k
  exact ⟨X, Y, by rw [exp_X, exp_Y, g_eq]⟩

end ExpSurjective

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.TensorModel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Weyl module inside the tensors of its diagram

A tensor in the product of exterior powers, one factor for each column of the diagram, is written as
a function on the column fillings `New.ColumnFilling`, which index the basis tensors.

* `New.fillingMatrix`: the integral matrix that embeds the Weyl module into tensors. Its row at a
  column filling holds the coordinates, in the standard basis, of the product of minors
  `New.fillingPoly` of that filling.
* `New.fillingMatrixOver_mul_schur`: the Schur matrix of a family of square matrices, one for each
  place `τ`, is the restriction of their action `New.minorsMatrix` on tensors.
* `New.span_fillingPoly`: the products of minors span the module of Borel semi-invariants, whose
  dual is the Weyl module.
* `New.exists_fillingMatrix_leftInverse`: the Weyl module is a direct summand of the integral
  tensors.
* `New.exists_fillingMatrix_mulVec_eq_iff_mem_span`: the Weyl module over `ℤ` consists of the
  integral tensors in the span over `ℚ` of the tensors of rational matrices.

Notions from other files:
* A `Tableau` lists the entries of each column; `tableauPoly R e T` is the product, over the columns
  of the tableau `T`, of the `minor` whose rows are the images under `e` of the entries. Here
  `minor R I` is the determinant of the variables `y` in the rows `I` and the first columns;
  `MatrixPoly ι R` is the ring of polynomials in these variables `y`, indexed by `ι × ℕ` (a row and
  a column number).
* `nablaBasis R n κ`, the standard basis, is a chosen basis of products of minors of the module
  `nablaFamily R n κ`, indexed by `WeylIndexFamily n κ`; `nablaCombination κ` takes a coordinate
  vector to its combination of this basis. A vector of the Weyl module is given by its coordinates
  `WeylIndexFamily n κ → R` in the dual basis.
* `rowSubst z` substitutes `z y` for `y`, and row `i` of `schur κ z` holds the coordinates of
  `rowSubst z` of the basis element `i`; so `schur κ z` acts on the Weyl module.

## Relation to the literature

Known result: the Weyl module over `ℤ` as a direct summand as a ℤ-module of a tensor product of
exterior powers. Source: Akin, Buchsbaum and Weyman, Schur functors and Schur complexes.
-/

noncomputable section

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.«GL»

namespace New

section Tensors

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

/-- The strictly increasing sequences of length `h` in `Fin N`. -/
abbrev IncreasingMap (N h : ℕ) : Type := {f : Fin h → Fin N // StrictMono f}

/-- The Cauchy–Binet formula as a sum over increasing sequences: the determinant of the product of
an `h × N` and an `N × h` matrix is the sum, over the increasing sequences `I` of length `h`, of
the products of the two minors at `I`. -/
lemma det_mul_eq_sum_increasing {N h : ℕ}
    (A : Matrix (Fin h) (Fin N) R) (B : Matrix (Fin N) (Fin h) R) :
    (A * B).det =
      ∑ I : IncreasingMap N h, (A.submatrix id I.val).det * (B.submatrix I.val id).det := by
  -- A set `S` of `h` indices is the same as its increasing enumeration `enumSubset S`.
  let enum (S : Set.powersetCard (Fin N) h) : IncreasingMap N h :=
    ⟨enumSubset S, (Set.powersetCard.ofFinEmbEquiv.symm S).strictMono⟩
  have h_bij : Function.Bijective enum :=
    ⟨fun S S' h_eq ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective
        (DFunLike.coe_injective (congrArg Subtype.val h_eq)),
      fun ⟨f, hf⟩ ↦ ⟨Set.powersetCard.ofFinEmbEquiv (.ofStrictMono f hf),
        by simp [enum, enumSubset]⟩⟩
  rw [det_mul_eq_sum_minors]
  exact Fintype.sum_bijective enum h_bij _ _ fun _ ↦ mul_comm _ _

/-- For an `h` by `n τ` matrix `c`, the determinant of `c y`, where `y` consists of the first `h`
columns of the variables at the place `τ`, is the sum over increasing row numbers `I` of the minor
of `c` with columns `I` times the minor of `y` with rows `I`. Here `rankAt n τ` is the number of
elements of `n τ`, and the row numbers are read as elements of `n τ` through their numbering
`rowEquivFin n τ`. -/
lemma det_sum_smul_X (τ : Φ) {h : ℕ} (c : Matrix (Fin h) (n τ) R) :
    (of fun s t : Fin h ↦ ∑ a : n τ, c s a • X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ))).det =
      ∑ I : IncreasingMap (rankAt n τ) h, (c.submatrix id ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by
  have hproduct : (of fun s t : Fin h ↦
      ∑ a : n τ, c s a • X (R := R) ((⟨τ, a⟩ : Σ τ, n τ), (t : ℕ))) =
        ((c.submatrix id (rowEquivFin n τ).symm).map C :
            Matrix (Fin h) (Fin (rankAt n τ)) (MatrixPoly (Σ τ : Φ, n τ) R)) *
          of fun (a : Fin (rankAt n τ)) (t : Fin h) ↦
            X (R := R) ((⟨τ, (rowEquivFin n τ).symm a⟩ : Σ τ, n τ), (t : ℕ)) := by
    ext s t : 1
    simp only [mul_apply, map_apply, submatrix_apply, of_apply, id_eq, smul_eq_C_mul]
    exact (Equiv.sum_comp (rowEquivFin n τ).symm _).symm
  rw [hproduct, det_mul_eq_sum_increasing]
  -- Both sides are products of the same minors, by the definition of the matrix of variables.
  exact Finset.sum_congr rfl fun I _ ↦ by
    simp [smul_eq_C_mul, RingHom.map_det, minor, Matrix.submatrix, Matrix.map,
      Function.comp_def]

variable (n κ) in
/-- The index set of the basis tensors for the diagram with `κ τ h` columns of height `h` at `τ`,
for the heights below the rank `rankAt n τ`, the number of elements of `n τ`: an increasing sequence
of `h` row numbers for each column. -/
abbrev ColumnFilling : Type :=
  ∀ (τ : Φ) (h : Fin (rankAt n τ)), Fin (κ τ h) → IncreasingMap (rankAt n τ) h

/-- The tableau of a column filling at `τ`, with row numbers read as rows through `rowEquivFin n τ`,
the numbering of `n τ` by `Fin (rankAt n τ)`. -/
def fillingRows (T : ColumnFilling n κ) (τ : Φ) : Tableau (n τ) (rankAt n τ) (κ τ) :=
  fun (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) ↦ (rowEquivFin n τ).symm ((T τ h j).1 s)

variable [Fintype Φ]

variable (R) in
/-- The product of the minors of the variables on the columns of a filling: a column of height `h`
gives the minor with the rows of its entries and the first `h` columns of variables. -/
def fillingPoly (T : ColumnFilling n κ) : MatrixPoly (Σ τ : Φ, n τ) R :=
  ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (fillingRows T τ)

end Tensors

section Action

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ]

variable [DecidableEq Φ]

omit [DecidableEq Φ] [Fintype Φ] in
/-- Substituting `z y` for the variables `y` in the minor with rows `J` at the place `τ` gives the
sum, over increasing row numbers `I`, of the minor of `z τ` with rows `J` and columns `I` times the
minor of `y` with rows `I`. -/
lemma rowSubst_minor_comp_sigmaMk (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (J : Fin h → n τ) :
    rowSubst z (minor R (Sigma.mk τ ∘ J)) = ∑ I : IncreasingMap (rankAt n τ) h,
      ((z τ).submatrix J ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by
  refine Eq.trans ?_ (det_sum_smul_X τ ((z τ).submatrix J id))
  simp [minor, AlgHom.map_det, rowSubst, Matrix.map]

/-- For a family of tableaux `U`, substituting `z y` for the variables `y` in the product of the
minors on the columns of `U` gives the sum over column fillings `T` of the product of minors
`fillingPoly` of `T`, times the product over the columns of the minor of `z τ` with rows from `U`
and columns from `T`, where `τ` is the place of the column. -/
lemma rowSubst_prod_tableauPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (U : ∀ τ : Φ, Tableau (n τ) (rankAt n τ) (κ τ)) :
    rowSubst z (∏ τ : Φ, tableauPoly R (Sigma.mk τ) (U τ)) =
      ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((z τ).submatrix (U τ h j) (fillingRows T τ h j)).det) • fillingPoly R T := by
  simp only [fillingPoly, tableauPoly, map_prod, rowSubst_minor_comp_sigmaMk, Fintype.prod_sum,
    Finset.prod_smul]
  -- The rows of the column filling are `fillingRows T` by definition.
  rfl

end Action

section Embedding

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

variable (n κ) in
/-- The integral matrix of the embedding of the Weyl module into tensors: row `T` holds the
coordinates, in the standard basis, of the product of minors of `T`. -/
def fillingMatrix : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℤ :=
  of fun T : ColumnFilling n κ ↦ invFun (nablaCombination (R := ℤ) κ) (fillingPoly ℤ T)

variable (R n κ) in
/-- The matrix `fillingMatrix` with its entries mapped into `R`. -/
abbrev fillingMatrixOver : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) R :=
  (fillingMatrix n κ).map (Int.cast : ℤ → R)

lemma fillingMatrixOver_int : fillingMatrixOver ℤ n κ = fillingMatrix n κ := by
  ext T i
  simp

/-- For a column filling `T` (an increasing sequence of rows in each column of the diagram `κ`), the
row `T` of the embedding `fillingMatrixOver` of the Weyl module into tensors is the coordinate
vector of the product of minors `fillingPoly R T`: the map `nablaCombination`, which takes
coordinates to the combination of the standard basis of products of minors, sends it to that
product. -/
lemma nablaCombination_fillingMatrixOver (T : ColumnFilling n κ) :
    nablaCombination κ (fillingMatrixOver R n κ T : WeylIndexFamily n κ → R) = fillingPoly R T := by
  -- By definition, row `T` of `fillingMatrix` holds coordinates of `fillingPoly ℤ T`.
  have hZ : ∑ i : WeylIndexFamily n κ, fillingMatrix n κ T i • nablaBasis ℤ n κ i =
      fillingPoly ℤ T :=
    sum_coords_nablaBasis (prod_tableauPoly_mem_nabla (T := fillingRows T))
  have hmap : MvPolynomial.map (Int.castRingHom R) (fillingPoly ℤ T) = fillingPoly R T := by
    simp [fillingPoly, tableauPoly, minor, RingHom.map_det, Matrix.map]
  -- Apply the change of rings from `ℤ` to `R` to the expansion over `ℤ`.
  simp [← hmap, ← hZ, Fintype.linearCombination_apply, smul_eq_C_mul]

/-- The embedding `fillingMatrixOver` of the Weyl module into tensors sends the vector `weylEval`,
of the values at `y` of the standard basis of products of minors, to the vector whose coordinate at
a column filling `T` is the value at `y` of the product of minors `fillingPoly R T`. -/
lemma fillingMatrixOver_mulVec_weylEval (y : (Σ τ : Φ, n τ) × ℕ → R) (T : ColumnFilling n κ) :
    (fillingMatrixOver R n κ *ᵥ weylEval n κ y) T = eval y (fillingPoly R T) := by
  simp [← nablaCombination_fillingMatrixOver T, Fintype.linearCombination_apply, mulVec, dotProduct,
    weylEval]

/-- For a tensor `v`, given by its values on column fillings, the transposed embedding
`(fillingMatrixOver R n κ)ᵀ` takes `v` to the coordinates of the combination with coefficients `v`
of the products of minors `fillingPoly`. Here `nablaCombination` takes coordinates to the
combination of the standard basis of products of minors. -/
lemma nablaCombination_transpose_mulVec (v : ColumnFilling n κ → R) :
    nablaCombination κ ((fillingMatrixOver R n κ)ᵀ *ᵥ v) =
      ∑ T : ColumnFilling n κ, v T • fillingPoly R T := by
  -- The transposed matrix sends `v` to the combination of the rows with coefficients `v`.
  simp only [mulVec_transpose, vecMul_eq_sum, map_sum, map_smul, nablaCombination_fillingMatrixOver]

variable (R n κ) in
/-- The module `nablaFamily R n κ` of Borel semi-invariants is the span of the products of minors
`fillingPoly R T` over all column fillings `T`, the coordinates of the tensor of the variables. -/
lemma span_fillingPoly :
    Submodule.span R (Set.range fun T : ColumnFilling n κ ↦ fillingPoly R T) =
      nablaFamily R n κ := by
  apply le_antisymm
  · exact Submodule.span_le.2 <| Set.range_subset_iff.2 fun T ↦
      prod_tableauPoly_mem_nabla (T := fillingRows T)
  · rw [← range_nablaCombination, Fintype.range_linearCombination, Submodule.span_le,
      Set.range_subset_iff]
    intro i
    -- Substituting the identity matrices into a basis element, a product of minors with rows in
    -- any order, expands it in the products with increasing rows.
    have h_expand : nablaBasis R n κ i =
        ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
          ((1 : Matrix (n τ) (n τ) R).submatrix ((i τ).val h j) (fillingRows T τ h j)).det) •
            fillingPoly R T :=
      (rowSubst_one _).symm.trans (rowSubst_prod_tableauPoly (fun _ ↦ 1) fun τ : Φ ↦ (i τ).val)
    rw [h_expand]
    exact Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- The integral matrix `fillingMatrix`, which embeds the Weyl module of the diagram `κ` (with basis
indexed by `WeylIndexFamily n κ`) into tensors (with basis indexed by column fillings), has an
integral left inverse. So the Weyl module is a direct summand of the integral tensors. -/
lemma exists_fillingMatrix_leftInverse :
    ∃ Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ, Q * fillingMatrix n κ = 1 := by
  -- The map from tensors onto the span of the products of minors splits, as its target is free:
  -- choose a tensor `v i` over each basis element.
  have h_onto (i : WeylIndexFamily n κ) : ∃ v : ColumnFilling n κ → ℤ,
      ∑ T : ColumnFilling n κ, v T • fillingPoly ℤ T = nablaBasis ℤ n κ i := by
    rw [← Submodule.mem_span_range_iff_exists_fun, span_fillingPoly, nablaBasis]
    exact prod_tableauPoly_mem_nabla
  choose v hv using h_onto
  refine ⟨of v, funext fun i : WeylIndexFamily n κ ↦ ?_⟩
  apply nablaCombination_injective
  have h_row : (of v * fillingMatrix n κ) i = (fillingMatrixOver ℤ n κ)ᵀ *ᵥ v i := by
    rw [fillingMatrixOver_int, mulVec_transpose, mul_apply_eq_vecMul]
    rfl
  rw [h_row, nablaCombination_transpose_mulVec, hv]
  simp [one_apply, Fintype.linearCombination_apply]

end Embedding

end New
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Weyl kernel and its Gram matrix: the hook number bound, positivity, Schur's lemma

This file studies the reproducing kernel `K(x, y) = f(yᵀ x)` (`New.weylKernel`), where
`f = New.highestPoly` is the product of leading principal minors. `G = New.weylGram` is the integer
Gram matrix of `K` in the basis `b_i = New.nablaBasis` (products of minors) of the semi-invariants
`New.nablaFamily`. The hook number `New.hookNumber κ N = ⟨f, f⟩ = f(∂) f(0)` is the Fock pairing
of `f` with itself. It is positive and at most `(L ^ L) ^ 3` when the diagrams have at most `L`
boxes in total (`New.hookNumber_pos`, `New.hookNumber_le`). This file also proves that the unitary
group is Zariski dense, and derives Schur's lemma for the Schur matrices.

## Main definitions and results

* `New.toPoly_weylEval`, `New.toPoly_schur`: `New.toPoly`, `ξ ↦ ∑ (G ξ)_i b_i`, sends the vector
  `ev_y = (b_i(y))` (`New.weylEval`) to `K(·, y)`. It turns the Schur matrix of `z` into
  substitution of `zᵀ`, applied after multiplying by the determinant powers `New.detPow` with
  exponents `New.schurDetExp`.
* `New.fillingMatrix_transpose_mul_self`: `G` is the matrix of the form restricted from tensors.
  Hence `G` is symmetric, positive definite, and makes the Schur matrices of `g` and `gᵀ` adjoint
  (`New.weylGram_isSymm`, `New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`).
* `New.mem_range_scalar_of_commute_schur`: a matrix that commutes with `New.schur κ g` for all
  unitary `g` is scalar.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## Positivity and a bound for the hook number

* `New.hookNumber_pos`, `New.hookNumber_le`: the hook number is positive, and at most
  `(L ^ L) ^ 3` when the diagrams have at most `L` boxes in total.
-/

section Hook

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Finsupp _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.RingHom

namespace New

variable {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}

/-- The hook number, the Fock pairing of `New.highestPoly ℤ κ N` with itself, is positive. -/
@[simp]
lemma hookNumber_pos : 0 < hookNumber κ N := by
  -- `highestPoly ℤ κ N` is nonzero, since its value at the identity array is `1`.
  have h_eval : eval (permArray fun τ (i : Fin (N τ)) ↦ (i : ℕ)) (highestPoly ℤ κ N) = 1 := by
    simp [highestPoly, tableauPoly, minor, map_det, Matrix.map, permArray, Fin.val_inj,
      ← diagonal.eq_1]
  have h_ne : highestPoly ℤ κ N ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_eval
  -- Over `ℤ` conjugation is trivial, so `fockPairing_star_self_pos` is the claim.
  have h_star : MvPolynomial.map (starRingEnd ℤ) (highestPoly ℤ κ N) = highestPoly ℤ κ N :=
    MvPolynomial.ext _ _ fun d ↦ by simp
  simpa only [hookNumber, h_star] using fockPairing_star_self_pos h_ne

@[simp]
lemma hookNumber_ne_zero : hookNumber κ N ≠ 0 := hookNumber_pos.ne'

end New

end Hook

/-!
## The kernel and the Gram matrix

Linear identities are tested on the vectors `weylEval n κ y` (`New.GL.ext_weylEval`). An array `y`
has rows `(τ, a)` and columns in `ℕ`; `New.diagramWeight` is the partition with `κ τ h` columns of
height `h`.
-/

section Gram

open _root_.MvPolynomial _root_.Module _root_.GRHReadable.New _root_.GRHReadable.New.«GL» _root_.ComplexOrder _root_.Sigma _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ : Type}
  {R S : Type _} [CommRing R] [CommRing S] [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S)
  (N : Φ → ℕ) (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
  (ξ η : WeylIndexFamily n κ → R) (s : Φ → R) (y : (Σ τ : Φ, n τ) × ℕ → R)

namespace New.GL

/-! ### Evaluation vectors and the kernel -/

/-- For an array `y` and enumerations `e τ` of the rows, the square matrix at the place `τ` with
`(a, b)` entry `y((τ, a), e τ b)`: the columns of block `τ` numbered below `|n τ|`. -/
def squarePart (τ : Φ) : Matrix (n τ) (n τ) R := of fun a b : n τ ↦ y (⟨τ, a⟩, e τ b)

/-- Every evaluation vector `ev_y` is the image of the evaluation vector at the permutation array
of `e` under the Schur matrix of the square part `New.GL.squarePart e y` of `y`. -/
lemma schur_squarePart_mulVec :
    schur κ (squarePart e y) *ᵥ weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)) =
      weylEval n κ y := by
  -- `squarePart e y` times the permutation array `permArray e` agrees with `y` in the columns below
  -- `rankAt n τ`, the only ones that the basis minors read.
  set w : (Σ τ : Φ, n τ) × ℕ → R := permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)
  have h_frame : schur κ (squarePart e y) *ᵥ weylEval n κ w =
      weylEval n κ fun ⟨⟨τ, i⟩, k⟩ ↦ ∑ a : n τ, squarePart e y τ i a * w (⟨τ, a⟩, k) := by
    simpa only [schurDetExp_self, detPow_zero, map_one, one_smul] using
      schur_mulVec_weylEval (FitsRanks.refl (κ := κ)) (squarePart e y) w
  have h_agree (τ : Φ) (i : n τ) (k : ℕ) (hk : k < rankAt n τ) :
      ∑ a : n τ, squarePart e y τ i a * w (⟨τ, a⟩, k) = y (⟨τ, i⟩, k) := by
    lift k to Fin (rankAt n τ) using hk
    simp [squarePart, w, permArray, Fin.val_inj, ← eq_symm_apply]
  rw [h_frame]
  ext i
  simp (disch := omega) only [weylEval, nablaBasis, tableauPoly, minor, map_prod, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.map, of_apply, eval_X, Function.comp_apply, h_agree]

/-- Two linear maps `L`, `L'` into a free module over a domain are equal if they agree on the
evaluation vectors `weylEval n κ y`. It is enough to take the arrays `y` whose entries lie in an
infinite set `s` and at which `detPow R n d`, the product of the powers `d τ` of the determinants
of the square blocks, does not vanish. -/
lemma ext_weylEval [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {L L' : (WeylIndexFamily n κ → R) →ₗ[R] M} {s : Set R} (d : Φ → ℕ)
    (h_agree : ∀ y : (Σ τ : Φ, n τ) × ℕ → R, (∀ p : (Σ τ : Φ, n τ) × ℕ, y p ∈ s) →
      eval y (detPow R n d) ≠ 0 → L (weylEval n κ y) = L' (weylEval n κ y))
    (hs_infinite : s.Infinite) : L = L' := by
  -- As `M` is free, it suffices to compare `ℓ (L eᵢ)` and `ℓ (L' eᵢ)` for linear forms `ℓ`.
  ext i
  refine eval_apply_injective R (LinearMap.ext fun ℓ ↦ ?_)
  -- These are the coefficients of two combinations `P L`, `P L'` of the independent `b_j * D`, with
  -- `D = detPow R n d`, which agree at every `y` with entries in the infinite set `s`: by
  -- `h_agree` if `D y ≠ 0`, and trivially if `D y = 0`.
  let P (F : (WeylIndexFamily n κ → R) →ₗ[R] M) : MatrixPoly (Σ τ : Φ, n τ) R :=
    ∑ j : WeylIndexFamily n κ, ℓ (F (Pi.single j 1)) • (nablaBasis R n κ j * detPow R n d)
  have h_value (F : (WeylIndexFamily n κ → R) →ₗ[R] M) (y : (Σ τ : Φ, n τ) × ℕ → R) :
      eval y (P F) = ℓ (F (weylEval n κ y)) * eval y (detPow R n d) := by
    rw [pi_eq_sum_univ' (weylEval n κ y)]
    simp [P, ← mul_assoc, sum_mul, mul_comm _ (ℓ _), weylEval]
  have h_poly : P L = P L' := funext_set (fun _ ↦ s) (fun _ ↦ hs_infinite) fun y hy ↦ by
    by_cases hD : eval y (detPow R n d) = 0
    · simp [h_value, hD]
    · rw [h_value, h_value, h_agree y (fun p ↦ hy p (Set.mem_univ p)) hD]
  exact (linearIndependent_nablaBasis_mul_detPow d).eq_coords_of_eq h_poly i

section

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

lemma map_weylKernel : MvPolynomial.map φ (weylKernel n κ y) = weylKernel n κ (φ ∘ y) := by
  simp [weylKernel, rowSubst, map_bind₁, ← C_mul']

/-- `f(yᵀ x)` as a polynomial in `x`: the product of the leading minors of `yᵀ x`. -/
lemma rowSubst_highestPoly :
    rowSubst (fun τ : Φ ↦ of fun (i : Fin (N τ)) (a : n τ) ↦ y (⟨τ, a⟩, i)) (highestPoly R κ N) =
      ∏ τ : Φ, ∏ h ∈ range (N τ),
        (of fun s t : Fin h ↦ ∑ a : n τ, y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det ^ κ τ h := by
  simp [highestPoly, prod_range, rowSubst, tableauPoly, minor, AlgHom.map_det, Matrix.map]

/-- The kernel is symmetric in `x` and `y`: `K(·, y)` is the generic kernel, whose coefficients are
polynomials in the variables for `y`, with `y` put in for its variables `x`, and the coefficient
variables kept as the new variables. -/
lemma weylKernel_symm :
    weylKernel n κ y = MvPolynomial.eval (C ∘ y)
      (weylKernel n κ (X : (Σ τ : Φ, n τ) × ℕ → MatrixPoly (Σ τ : Φ, n τ) R)) := by
  simp [weylKernel, rowSubst_highestPoly, ← C_mul', mul_comm, RingHom.map_det, Matrix.map]
  -- The minors of `yᵀ X` and `Xᵀ y` are determinants of transposed matrices.
  refine prod_congr rfl fun τ _ ↦ prod_congr rfl fun k _ ↦ ?_
  exact congrArg (fun M ↦ M ^ κ τ k) (det_transpose _).symm

end

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Multiplying `y` on the right by the upper triangular part of `b` scales the kernel `K(·, y)`
by `∏ b(τ, i, i) ^ λ(τ, i)`, with `λ = New.diagramWeight (rankAt n) κ`. -/
lemma weylKernel_borelMul (b : Φ × ℕ × ℕ → R) :
    weylKernel n κ (borelMul fst b y) =
      ((diagramWeight (rankAt n) κ).prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) •
        weylKernel n κ y := by
  -- By symmetry of the kernel, `weylKernel n κ y` is the generic kernel `K` with `y` put in for its
  -- polynomial variables, and in these variables `K` is semi-invariant.
  let A : Type _ := MatrixPoly (Σ τ : Φ, n τ) R
  let K : MatrixPoly (Σ τ : Φ, n τ) A := weylKernel n κ (X : (Σ τ : Φ, n τ) × ℕ → A)
  have h_semi : aeval (borelMul fst (C ∘ b) (C ∘ y) : (Σ τ : Φ, n τ) × ℕ → A) K =
      ((diagramWeight (rankAt n) κ).prod fun p k ↦ C (b (p.1, p.2, p.2)) ^ k) * aeval (C ∘ y) K :=
    mem_nabla.mp (weylKernel_mem_nablaFamily X) A (C ∘ b) (C ∘ y)
  have h_C_borelMul :
      (borelMul fst (C ∘ b) (C ∘ y) : (Σ τ : Φ, n τ) × ℕ → A) = C ∘ borelMul fst b y :=
    funext fun x ↦ by simp [borelMul]
  simp only [MvPolynomial.aeval_eq_eval, h_C_borelMul] at h_semi
  simpa [K, ← C_mul', map_finsuppProd, weylKernel_symm (R := R), comp_def] using h_semi

/-- For a vector ξ of the Weyl module over a commutative ring `R` and an array `y` over `R`, the
value at `y` of the polynomial `toPoly n κ ξ = Σ_i (Gξ)_i b_i` equals ev_yᵀ G ξ. Here the b_i are
the basis products of minors `nablaBasis`, indexed by `WeylIndexFamily n κ`, and
ev_y = `weylEval n κ y` is the vector of values b_i(y). G is the integer Gram matrix `weylGram`, the
coefficients of the generic kernel in the products b_i(x) b_j(y), mapped into `R`. -/
@[simp ←]
lemma eval_toPoly : MvPolynomial.eval y (toPoly n κ ξ) = weylEval n κ y ⬝ᵥ weylGramOver *ᵥ ξ := by
  simp [toPoly, mul_comm, linearCombination_apply, dotProduct, weylEval]

lemma nablaCombination_weylGramOver_mulVec :
    nablaCombination κ (weylGramOver *ᵥ ξ) = toPoly n κ ξ := rfl

omit [DecidableEq Φ] in
/-- The weight at `(τ, i)` is the weight at `(τ, i + 1)` plus `κ τ (i + 1)` when `i + 1 < N τ`:
the columns of height `i + 1` are counted at `i` but not at `i + 1`. -/
@[grind]
lemma diagramWeight_eq_succ_add (τ : Φ) (i : ℕ) :
    diagramWeight N κ (τ, i) =
      diagramWeight N κ (τ, i + 1) + if i + 1 < N τ then κ τ (i + 1) else 0 := by
  grind [diagramWeight_apply, =_ Ico_add_one_left_eq_Ioo, sum_eq_sum_Ico_succ_bot, Ico_eq_empty]

end New.«GL» namespace New

/-! ### The kernel formula -/

/-- The polynomial attached by the Gram matrix to the evaluation vector ev_y is the kernel x ↦
f(yᵀx), f the highest weight product of leading minors. -/
@[simp]
lemma toPoly_weylEval : toPoly n κ (weylEval n κ y) = weylKernel n κ y := by
  -- Expand the generic kernel `K` in the basis, with coefficients `c i` in `A = ℤ[Y]`; expand the
  -- `c i` in the basis again, which gives the Gram matrix; then specialise `Y` to `y`.
  let A : Type := MatrixPoly (Σ τ : Φ, n τ) ℤ
  let K : MatrixPoly (Σ τ : Φ, n τ) A := weylKernel n κ (X : (Σ τ : Φ, n τ) × ℕ → A)
  let c : WeylIndexFamily n κ → A := invFun (nablaCombination κ) K
  have hK : ∑ i, c i • nablaBasis A n κ i = K :=
    sum_coords_nablaBasis (weylKernel_mem_nablaFamily X)
  -- The monomial coefficients of `K` are semi-invariant in `Y` (`weylKernel_borelMul`), hence so is
  -- `c i`: the coordinates lie in any subgroup that holds all coefficients.
  have h_coeff (d : (Σ τ : Φ, n τ) × ℕ →₀ ℕ) : K.coeff d ∈ (nablaFamily ℤ n κ).toAddSubgroup := by
    simp [A, K, mem_nabla, aeval_eq_eval₂Hom, ← coeff_map, map_weylKernel, weylKernel_borelMul,
      comp_def]
  have hc (i : WeylIndexFamily n κ) : c i ∈ nablaFamily ℤ n κ :=
    coord_mem_of_coeff_mem _ 0 (by simpa [detPow_zero] using hK) h_coeff i
  have h_gram (i : WeylIndexFamily n κ) : ∑ j, weylGram n κ i j • nablaBasis ℤ n κ j = c i :=
    sum_coords_nablaBasis (hc i)
  -- Put `y` in for the variables `Y` of the coefficients.
  have hK_at_y : ∑ i, aeval y (c i) • nablaBasis R n κ i = weylKernel n κ y := by
    simpa [A, K, map_weylKernel, ← C_mul', comp_def] using congrArg (mapAlgHom (aeval y)) hK
  have hc_at_y (i : WeylIndexFamily n κ) :
      aeval y (c i) = (weylGramOver *ᵥ weylEval n κ y) i := by
    simp [← h_gram, ← eval_map, aeval_def, mulVec, dotProduct, weylEval]
  simp [← hK_at_y, hc_at_y, toPoly, linearCombination_apply]

@[simp]
lemma map_toPoly : MvPolynomial.map φ (toPoly n κ ξ) = toPoly n κ (φ ∘ ξ) := by
  simp [toPoly, ← C_mul', linearCombination_apply, mulVec, dotProduct]

/-! ### The form restricted from tensors -/

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The kernel at `y` is the pairing of the tensor of `y` with the tensor of the variables. -/
lemma weylKernel_eq_sum_fillingPoly (y : (Σ τ : Φ, n τ) × ℕ → R) :
    weylKernel n κ y = ∑ T : ColumnFilling n κ, eval y (fillingPoly R T) • fillingPoly R T := by
  -- the Cauchy–Binet formula for one leading minor of `yᵀ x`
  let m (τ : Φ) (h : ℕ) (I : IncreasingMap (rankAt n τ) h) : MatrixPoly (Σ τ : Φ, n τ) R :=
    minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.1)
  have hminor (τ : Φ) (h : ℕ) :
      (of fun s t : Fin h ↦ ∑ a : n τ, y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det =
        ∑ I : IncreasingMap (rankAt n τ) h, eval y (m τ h I) • m τ h I := by
    refine (det_sum_smul_X τ (of fun s a ↦ y (⟨τ, a⟩, s))).trans (sum_congr rfl fun I _ ↦ ?_)
    rw [← det_transpose]
    simp only [m, minor, RingHom.map_det]
    congr 2
    exact Matrix.ext fun s t ↦ by simp
  simp_rw [weylKernel, rowSubst_highestPoly, prod_range, ← Fin.prod_const, hminor, Fintype.prod_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  simp [prod_smul, fillingPoly, tableauPoly, m, fillingRows, comp_def]

/-- Let F = `fillingMatrix n κ` be the integral matrix of the embedding of the Weyl module into
tensors, whose row `T` holds the coordinates of the product of minors of `T` in the standard basis.
Then FᵀF = `weylGram n κ`: the Gram matrix is that of the form on tensors for which the basis
tensors are orthonormal, restricted to the Weyl module. -/
lemma fillingMatrix_transpose_mul_self :
    (fillingMatrix n κ)ᵀ * fillingMatrix n κ = weylGram n κ := by
  -- Compare the polynomials of both matrices applied to an evaluation vector: each is the kernel.
  refine toLin'.injective
    (ext_weylEval 0 (fun y _ _ ↦ nablaCombination_injective ?_) Set.infinite_univ)
  have h_int : weylGramOver (R := ℤ) = weylGram n κ := Matrix.ext fun i j ↦ by simp
  have h_gram : nablaCombination κ (weylGram n κ *ᵥ weylEval n κ y) = weylKernel n κ y := by
    rw [← h_int, nablaCombination_weylGramOver_mulVec, toPoly_weylEval]
  rw [toLin'_apply, toLin'_apply, h_gram, weylKernel_eq_sum_fillingPoly, ← mulVec_mulVec,
    ← fillingMatrixOver_int, nablaCombination_transpose_mulVec]
  simp only [fillingMatrixOver_mulVec_weylEval]

/-- The integer Gram matrix `weylGram n κ` is symmetric. Its entries are the chosen coefficients of
the generic kernel `weylKernel n κ` in the products b_i(x) b_j(y) of the basis minor products
b = `nablaBasis`, indexed by `WeylIndexFamily n κ`. -/
lemma weylGram_isSymm : (weylGram n κ).IsSymm := by
  rw [← fillingMatrix_transpose_mul_self, IsSymm, transpose_mul, transpose_transpose]

/-! ### Schur matrices and substitution -/

/-- Let `R` be a domain of characteristic zero, and assume `FitsRanks n n' κ`: at each place τ,
|n_τ| ≤ |n'_τ| and `κ τ h = 0` for |n_τ| < h < |n'_τ|. For a family `z τ` of `n' τ × n τ` matrices
and a Weyl module vector ξ, the polynomial `toPoly n' κ` of S_κ(z)ξ, where S_κ(z) = `schur κ z` is
the Schur matrix, is x ↦ (ξ̂·D)(zᵀx). Here ξ̂ = `toPoly n κ ξ` = Σ_i (Gξ)_i b_i (G the Gram matrix,
b_i the basis minor products), and D = ∏_τ det_τ^{d_τ}, with det_τ the determinant of the variables
in block τ and its first |n_τ| columns. The exponent is d_τ = `schurDetExp n n' κ τ`, equal to
`κ τ |n_τ|` if |n_τ| < |n'_τ| and 0 otherwise. -/
@[simp]
lemma toPoly_schur (h_fits : FitsRanks n n' κ) [IsDomain R] [CharZero R]
    (z : (τ : Φ) → Matrix (n' τ) (n τ) R) (ξ : WeylIndexFamily n κ → R) :
    toPoly n' κ (schur κ z *ᵥ ξ) =
      rowSubst (fun τ : Φ ↦ (z τ)ᵀ) (toPoly n κ ξ * detPow R n (schurDetExp n n' κ)) := by
  -- Both sides are linear in `ξ`, so by `ext_weylEval` take `ξ = ev_y` with `D y ≠ 0`, and multiply
  -- by `D y`: the left side becomes the kernel at `z y`, that is `highestPoly` of rank `n'` at
  -- `yᵀ zᵀ x`.
  let D : MatrixPoly (Σ τ : Φ, n τ) R := detPow R n (schurDetExp n n' κ)
  -- The minors of `yᵀ x` of size below `rankAt n τ` give the kernel in rank `n`, the minor of size
  -- `rankAt n τ` is `det y * det x`, and the larger ones have exponent `0` by `h_fits`.
  have h_minors (y : (Σ τ : Φ, n τ) × ℕ → R) :
      ∏ τ : Φ, ∏ k ∈ range (rankAt n' τ),
        (of fun s t : Fin k ↦ ∑ a : n τ, y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det ^ κ τ k =
      D.eval y • (weylKernel n κ y * D) := by
    simp only [D, smul_eq_C_mul, detPow, minor, map_prod, map_pow, RingHom.map_det, weylKernel,
      rowSubst_highestPoly, ← prod_mul_distrib]
    congr with τ
    -- split the product at `k = rankAt n τ`; the factors after that one are `1`
    rw [← prod_range_mul_prod_Ico _ (h_fits τ).1, schurDetExp, mul_left_comm, ← mul_pow,
      (Ico ..).prod_eq_ite (rankAt n τ) (by simp_all [FitsRanks, Ne.lt_of_le']),
      ← (C.mapMatrix _).det_transpose, ← det_mul]
    simp [-det_mul, ← (equivFin (n τ)).symm.sum_comp, Matrix.map]
    rfl
  suffices h_lin : toPoly n' κ ∘ₗ toLin' (schur κ z) =
      (rowSubst fun τ ↦ (z τ)ᵀ).toLinearMap ∘ₗ LinearMap.mulRight R D ∘ₗ toPoly n κ from
    LinearMap.congr_fun h_lin ξ
  refine ext_weylEval (schurDetExp n n' κ) (fun y _ (hy : D.eval y ≠ 0) ↦ ?_) Set.infinite_univ
  change toPoly n' κ (schur κ z *ᵥ weylEval n κ y) =
    rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n κ (weylEval n κ y) * D)
  rw [← smul_right_inj hy, ← map_smul, ← map_smul, schur_mulVec_weylEval h_fits, toPoly_weylEval,
    toPoly_weylEval, ← h_minors, ← rowSubst_highestPoly, rowSubst_rowSubst, weylKernel]
  simp [mul_comm (z ..)]
  rfl

end New

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/

section SchurLemma

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.«GL» _root_.RingHom _root_.GRHReadable.Function _root_.Function

variable {Φ : Type} {K : Type _} [Field K] [CharZero K] [Fintype Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}

section Density

open _root_.Complex _root_.Function.Complex _root_.Matrix.Norms.L2Operator _root_.NormedSpace _root_.ComplexStarModule

/-- For a complex polynomial P in the entries of a family of square matrices, its value
`evalMatrix g P` at the family `g` is an entire function of `g`. -/
lemma GL.analyticOnNhd_evalMatrix {P : MvPolynomial ((τ : Φ) × n τ × n τ) ℂ} :
    AnalyticOnNhd ℂ (fun g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ ↦ evalMatrix g P) ⊤ :=
  -- `evalMatrix g P` is `P` evaluated at the entries of `g`, which are linear functions of `g`.
  .eval_linearMap ⟨⟨_, by tauto⟩, by tauto⟩ P

end Density

variable [DecidableEq Φ]

/-- Over a field `K` of characteristic zero, let `v₀` be the frame vector of the enumerations `e`,
the evaluation vector at the permutation array of `e`. Two linear maps that agree on
`schur κ g *ᵥ v₀` for all tuples `g` of invertible matrices are equal.

So the translates of the frame vector under the product of general linear groups span the module.
The reason is duality: they are the evaluation vectors at invertible arrays, and a polynomial that
vanishes on invertible matrices is zero.

In other words, the frame vector is cyclic for the product of the general linear groups. -/
lemma GL.ext_schur_weylEval (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    {M : Type*} [AddCommGroup M] [Module K M] {L L' : (WeylIndexFamily n κ → K) →ₗ[K] M}
    (h_agree : ∀ g : ∀ τ : Φ, GL (n τ) K,
      L (schur κ (fun τ : Φ ↦ (g τ).val) *ᵥ
          weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ))) =
        L' (schur κ (fun τ : Φ ↦ (g τ).val) *ᵥ
          weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)))) : L = L' := by
  -- By `ext_weylEval` it suffices to treat the vectors `weylEval n κ y` with `detPow K n 1`, the
  -- product of the determinants of the square blocks, non-zero at `y`. Such a vector is
  -- `schur κ g` applied to the frame vector, with `g = squarePart e y` invertible.
  refine ext_weylEval 1 (fun y _ hy ↦ ?_) Set.infinite_univ
  have h_unit (τ : Φ) : IsUnit (squarePart e y τ) := by
    -- After renumbering rows and columns, its determinant is the factor of `detPow` at `τ`.
    apply (isUnit_submatrix_equiv (rowEquivFin n τ).symm (e τ).symm).1
    simp_all [squarePart, detPow, minor, det_apply, isUnit_iff_isUnit_det, Finset.prod_eq_zero_iff]
  rw [← schur_squarePart_mulVec e y]
  exact h_agree fun τ ↦ (h_unit τ).unit

end New

end SchurLemma
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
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

section FockForm

namespace New

open _root_.MvPolynomial _root_.GRHReadable.New.«GL» _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ : Type} {R : Type _} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
  (ξ η : WeylIndexFamily n κ → R)

/-- The Fock pairing of the polynomial Σ_i (Gξ)_i b_i attached to ξ with b_k is the coordinate k of
HᵀGξ, where G is the Gram matrix and H the integer matrix of the Fock pairings ⟨b_i, b_j⟩. -/
lemma fockPairing_toPoly_nablaBasis_eq_mulVec (k : WeylIndexFamily n κ) :
    fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) =
      (((of fun i j : WeylIndexFamily n κ ↦
          fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j))ᵀ * weylGram n κ).map
        (Int.cast : ℤ → R) *ᵥ ξ) k := by
  have h_entry (i : WeylIndexFamily n κ) :
      (fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ k) : R) =
        fockPairing R (nablaBasis R n κ i) (nablaBasis R n κ k) := by
    simpa using map_fockPairing (Int.castRingHom R) (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ k)
  rw [map_mul_intCast, ← mulVec_mulVec, ← nablaCombination_weylGramOver_mulVec]
  simp [Fintype.linearCombination_apply, mulVec.eq_1 _ (weylGramOver *ᵥ ξ), dotProduct, h_entry,
    mul_comm]

omit [DecidableEq Φ] in
/-- The kernel at the permutation array of the row numbering `rowEquivFin` is the product of the
leading minors with the rows renamed, so its Fock pairing with itself is the hook number. -/
lemma fockPairing_weylKernel_permArray_self :
    fockPairing R (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ)))
        (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      hookNumber κ (rankAt n) := by
  let p (τ : Φ) : Matrix (Fin (rankAt n τ)) (n τ) R :=
    of fun i a ↦ permArray (fun (σ : Φ) (b : n σ) ↦ (rowEquivFin n σ b : ℕ)) (⟨τ, a⟩, i)
  have h_orth (τ : Φ) : p τ * (p τ)ᵀ = 1 := by
    ext i j
    rw [mul_apply, ← (rowEquivFin n τ).symm.sum_comp]
    simp [p, permArray, Fin.val_inj, one_apply, eq_comm]
  let f : MatrixPoly (Σ τ : Φ, Fin (rankAt n τ)) R := highestPoly R κ (rankAt n)
  calc fockPairing R (rowSubst p f) (rowSubst p f)
    _ = fockPairing R f f := by
      simp only [fockPairing_rowSubst p, rowSubst_rowSubst, h_orth, rowSubst_one]
    _ = hookNumber κ (rankAt n) := by
      simpa [f, hookNumber] using (map_fockPairing (Int.castRingHom R) (highestPoly ℤ κ (rankAt n))
        (highestPoly ℤ κ (rankAt n))).symm

end New

end FockForm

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

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

section

omit [CompactSpace 𝒪[F]]

/-! ### Decompositions -/

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
/-- Iwasawa–Bruhat decomposition and Iwahori factorisation with the same `u`. Let `n` be a finite
linearly ordered index type and `F` a field with a `ℤᵐ⁰`-valued valuation. For `g` in `GL n F` there
is an upper unitriangular `u` over `F` such that (a) `g = u t σ k` with `t` diagonal, `σ` a
permutation matrix and `k` in the pro-`p` Iwahori subgroup `I₁`, stated as `(t σ)⁻¹ u⁻¹ g ∈ I₁`; and
(b) if `g` is in `I₁`, then so is `u`, and `u⁻¹ g` is lower triangular. -/
lemma exists_iwasawa_bruhat (g : GL n F) :
    ∃ u ∈ unitriangular id F,
      -- (a)
      (∃ (t : n → Fˣ) (σ : Perm n), (diagGL t * permGL σ)⁻¹ * (u⁻¹ * g) ∈ proIwahori) ∧
      -- (b)
      (g ∈ proIwahori → u ∈ proIwahori ∧ ∀ i j : n, i < j → (u⁻¹ * g) i j = 0) := by
  -- Reduce all rows; u = g m⁻¹, so u⁻¹ g = m.
  obtain ⟨m, hm_tri, hm_K, p, hp⟩ := exists_row_reduction g .univ
  -- The pivot facts for every row: non-zero, first of largest valuation, zeros above it.
  obtain ⟨h_pivot_ne, hp_first, hp_above⟩ : (∀ i : n, m i (p i) ≠ 0) ∧
      (∀ i l : n, v (m i l) < v (m i (p i)) ∨ v (m i l) = v (m i (p i)) ∧ p i ≤ l) ∧
      ∀ i : n, ∀ r < i, m r (p i) = 0 := by
    simpa only [Finset.mem_univ, true_implies, forall_and] using hp
  -- The pivot columns are distinct, since m vanishes above each non-zero pivot.
  have hp_inj : p.Injective := .of_lt_imp_ne fun i j h_lt h_eq ↦
    h_pivot_ne i (by simpa [h_eq] using hp_above j i h_lt)
  lift p to Perm n using Finite.injective_iff_bijective.mp hp_inj
  let t (i : n) : Fˣ := .mk0 (m i (p i)) (h_pivot_ne i)
  have h_um : (g / m)⁻¹ * g = m := by rw [inv_div, div_mul_cancel]
  refine ⟨g / m, hm_tri, ⟨t, p⁻¹, ?_⟩, fun hg ↦ ⟨div_mem hg (hm_K hg), ?_⟩⟩
  · -- Dividing each row by its pivot and moving the pivots to the diagonal gives an element of
    -- `proIwahori`: entries left of a pivot have smaller valuation, the others at most the same.
    -- Row `i` of the product is row `p⁻¹ i` of `m` divided by its pivot, which is in column `i`.
    have h_entry (i j : n) : ((diagGL t * permGL p⁻¹)⁻¹ * m) i j =
        (m (p.symm i) i)⁻¹ * m (p.symm i) j := by simp [t, ← map_inv, mul_assoc, toMatrix_mul_apply]
    have h_row (i l : n) : v (m (p.symm i) l) < v (m (p.symm i) i) ∨
        v (m (p.symm i) l) = v (m (p.symm i) i) ∧ i ≤ l := by simpa using hp_first (p.symm i) l
    have h_ne (i : n) : m (p.symm i) i ≠ 0 := by simpa using h_pivot_ne (p.symm i)
    have h_pos (i : n) : 0 < v (m (p.symm i) i) := v.pos_iff.mpr (h_ne i)
    rw [h_um, mem_proIwahori]
    simp only [h_entry, map_mul, map_inv₀]
    refine ⟨fun i j ↦ ?_, fun i j h_lt ↦ ?_, fun i ↦ by simp [h_ne i]⟩
    · rw [inv_mul_le_one₀ (h_pos i)]
      exact (h_row i j).elim le_of_lt fun ⟨h_eq, _⟩ ↦ h_eq.le
    · rw [inv_mul_lt_one₀ (h_pos i)]
      exact (h_row i j).resolve_right fun ⟨_, h_le⟩ ↦ h_le.not_gt h_lt
  · -- For m in `proIwahori` the pivot of row `i` is the diagonal entry, so m vanishes above it.
    have h_pivot_diag (i : n) : p i = i := by
      -- row `i` has valuation `1` on the diagonal, less than `1` left of it, at most `1` right
      obtain ⟨hm_int, hm_below, -⟩ := mem_proIwahori.mp (hm_K hg)
      have h_diag_one : v (m i i) = 1 := v_diag_eq_one_of_mem_proIwahori (hm_K hg) i
      grind
    intro i j h_lt
    simpa [h_um, h_pivot_diag j] using hp_above j i h_lt

/-! ### Conjugation by the torus and the operators `U_t` -/

/-- For a dominant diagonal `t` (`New.dominantTorus`: `v (t i)` increases with `i`) and `g : GL n F`
in the pro-`p` Iwahori subgroup `I₁`, some upper unitriangular `u` in `I₁` has
`diag(t)⁻¹ * (u⁻¹ * g) * diag(t)` in `I₁`. -/
lemma exists_unipotent_conj_mem_proIwahori (ht : t ∈ dominantTorus) (hg : g ∈ proIwahori) :
    ∃ u ∈ unitriangular id F ⊓ proIwahori, (diagGL t)⁻¹ * (u⁻¹ * g) * diagGL t ∈ proIwahori := by
  -- Iwahori factorisation: g = u m in `proIwahori`, u upper unitriangular and m lower triangular.
  obtain ⟨u, hu, -, h_fact⟩ := exists_iwasawa_bruhat g
  obtain ⟨huK, h_lower⟩ : u ∈ proIwahori ∧ ∀ i j : n, i < j → (u⁻¹ * g) i j = 0 := h_fact hg
  -- As `t` is dominant, the lower triangular `u⁻¹ * g` is block triangular for the valuations
  -- of `t⁻¹`.
  have h_tri : (u⁻¹ * g).val.BlockTriangular fun i : n ↦ v ((t⁻¹ i : Fˣ) : F) := fun i j hij ↦ by
    have h_lt : v (t i : F) < v (t j : F) := by simpa [inv_lt_inv₀, zero_lt_iff] using hij
    exact h_lower i j (ht.reflect_lt h_lt)
  have h_conj : diagGL t⁻¹ * (u⁻¹ * g) * (diagGL t⁻¹)⁻¹ ∈ proIwahori :=
    diagGL_conj_mem_proIwahori (mul_mem (inv_mem huK) hg) h_tri
  exact ⟨u, ⟨hu, huK⟩, by rwa [map_inv, inv_inv] at h_conj⟩

end

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
/-- Let `n` be a finite linearly ordered index type and `F` a field with a `ℤᵐ⁰`-valued valuation
and compact ring of integers. For a smooth representation `ρ` of `GL n F`, dominant diagonal `t`,
`t'` and a vector `x` fixed by the pro-`p` Iwahori subgroup `I₁` (`x ∈ levelSpace ρ.ρ proIwahori`),
the operators `U_t = compactMean ρ.ρ proIwahori ∘ ρ (diagGL t)` (apply `ρ(t)`, then take the mean
over `I₁`) satisfy `U_t (U_t' x) = U_(t * t') x`. -/
@[local simp]
lemma compactMean_diagGL_compactMean_diagGL (ht : t ∈ dominantTorus) (ht' : t' ∈ dominantTorus)
    (hx : x ∈ levelSpace ρ.ρ proIwahori) :
    compactMean ρ.ρ proIwahori (ρ (diagGL t) (compactMean ρ.ρ proIwahori (ρ (diagGL t') x))) =
      compactMean ρ.ρ proIwahori (ρ (diagGL (t * t')) x) := by
  -- The inner mean drops out: each k in `proIwahori` is u · (u⁻¹ k), where t conjugates u into
  -- `proIwahori` and u⁻¹ k fixes ρ(t') x, since t'⁻¹ u⁻¹ k t' lies in `proIwahori`.
  rw [map_mul, map_mul, Module.End.mul_apply]
  refine map_compactMean_of_factor (fun _ ↦ compactMean_apply) fun k hk ↦ ?_
  obtain ⟨u, hu, h_conj⟩ : ∃ u ∈ unitriangular id F ⊓ proIwahori,
      (diagGL t')⁻¹ * (u⁻¹ * k) * diagGL t' ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht' hk
  -- `u⁻¹ * k` fixes `ρ (diagGL t') x`: its conjugate by `diagGL t'` lies in `I₁`, so fixes `x`
  have hx_fix : ρ.ρ ((diagGL t')⁻¹ * (u⁻¹ * k) * diagGL t') x = x := by
    simpa using hx ⟨(diagGL t')⁻¹ * (u⁻¹ * k) * diagGL t', h_conj⟩
  refine ⟨u, conj_unitriangular_mem_proIwahori ht hu, ?_⟩
  simpa [Representation.inv_apply_eq_iff] using hx_fix

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators of GL_n at a finite place and local criteria for principal level

Let w be a finite place with uniformiser ϖ, let K = `New.localIntGL` = GL_n(O_w), and let k_w be the
residue field. `New.basicDoubleCoset` n w j is the set of g with g and ϖ g⁻¹ integral and det g of
order j. T_j = `New.heckeGL` is the action of its indicator function with vol K = 1. On K-fixed
vectors, T_j is computed as a sum over subspaces of k_w^n, and T_i and T_j are related when
n = i + j.

## Main definitions and results

* `New.basicCosetRep`, `New.basicDoubleCoset_eq`: a representative for each subspace;
  `New.basicDoubleCoset` is one double coset.
* `New.heckeGL_eq_sum`: on K-fixed vectors, T_j is a sum over the subspaces of dimension j.
* `New.heckeGL_dual`: for n = i + j, T_j is ϖ times the operator of the inverse coset of T_i.
* `New.sub_one_mem_span_iff_atPlace`: for an integral point, a congruence modulo `a` is tested at
  the primes dividing `a`.
* `New.inf_supportedOn_le_principalLevel`: integral points supported on primes that, with their
  conjugates, do not divide `a` have principal level `a`.
* `New.block_embFin`: the block matrix `diag (γ, 1)`, relabelled along `ε`, commutes with the
  embedding into finite adeles.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives
  g of G/K (zero if infinitely many terms are nonzero): the action of f for vol K = 1.
* `New.U.block`: The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
  matrices, along a bijection of the disjoint union of m and l with n.

## Relation to the literature

Known result: the decomposition of the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) into single
cosets, indexed by the subspaces of dimension j of k_w^n.

See also `Lib.Adelic.Unitary.CongruenceLevels`.
-/

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.WithZero _root_.Projectivization

namespace New

section

variable (n : Type*)
  {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  (w : FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

/-- The group GL_n(O_w) = `New.localIntGL` n w is compact. -/
instance instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL : CompactSpace (localIntGL n w) := isCompact_iff_compactSpace.mp (isCompact_localIntGL w)

/-! ### Congruence subgroups of GL_n(O_w) -/

end

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [local simp] WithZero.exp_neg

/-! ### Reduction of matrices and the kernel of the reduction -/

/-- The map from E_w to the residue field at w that reduces integral elements and sends all
others to 0. -/
def residueOrZero (x : LocField w) : ResField w :=
  if h : v x ≤ 1 then residue (LocInt w) ⟨x, h⟩ else 0

/-- The kernel, in column vectors over the residue field at w, of the entrywise reduction
`New.residueOrZero` of the matrix z. -/
abbrev residueKer (z : Matrix m n (LocField w)) : Submodule (ResField w) (n → ResField w) :=
  (z.map residueOrZero).mulVecLin.ker

lemma residueOrZero_coe (y : LocInt w) : residueOrZero y.val = residue (LocInt w) y :=
  dite_eq_left y.prop

/-- `New.residueOrZero` x vanishes exactly when x is not a unit of the local integers, that is
when v x ≠ 1. -/
@[simp]
lemma residueOrZero_eq_zero {x : LocField w} : residueOrZero x = 0 ↔ v x ≠ 1 := by
  rw [residueOrZero, dite_eq_right_iff]
  -- An integral element has residue `0` exactly when its valuation is `< 1`.
  exact (forall_congr' fun _ ↦ residue_eq_zero_iff_valuation_lt_one).trans (by grind)

lemma residueOrZero_eq_zero_iff_lt {x : LocField w} (hx_le : v x ≤ 1) :
    residueOrZero x = 0 ↔ v x < 1 :=
  residueOrZero_eq_zero.trans hx_le.lt_iff_ne.symm

omit [DecidableEq n] in
/-- For matrices z and y with integral entries, the entrywise reduction `New.residueOrZero` of
z * y is the product of the reductions of z and of y. -/
lemma map_residueOrZero_mul {y : Matrix n n (LocField w)} (hz : ∀ (i : m) (j : n), v (z i j) ≤ 1)
    (hy : ∀ i j : n, v (y i j) ≤ 1) :
    (z * y).map residueOrZero = z.map residueOrZero * y.map residueOrZero := by
  ext a b
  -- The entry of `z * y` comes from a sum of products in the local integers.
  let s : LocInt w := ∑ k, ⟨z a k, hz a k⟩ * ⟨y k b, hy k b⟩
  simpa [s, mul_apply, residueOrZero, hz, hy] using residueOrZero_coe s

omit [DecidableEq n] in
/-- For a matrix x over a field k with columns indexed by n, the number of columns minus the rank
of x is the dimension of the kernel of x acting on column vectors. -/
lemma card_sub_rank_eq_finrank_ker {k : Type*} [Field k] (x : Matrix m n k) :
    Fintype.card n - x.rank = finrank k x.mulVecLin.ker := by
  grind [finrank_pi, rank, x.mulVecLin.finrank_range_add_finrank_ker]

/-! ### The double cosets and their parametrisation by subspaces -/

/-- For a uniformiser ϖ of E_w and a set s of indices, the diagonal matrix with ϖ on s and 1
elsewhere lies in the double coset `New.basicDoubleCoset` n w #s. -/
lemma diagGL_ite_mem_basicDoubleCoset (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    diagGL (fun i : n ↦ if i ∈ s then ϖ else 1) ∈ basicDoubleCoset n w #s := by
  classical
  -- Each condition is read off the diagonal entries. `coe_units_inv` is left out so that the
  -- inverse stays the image of a unit under `diagGL`.
  simp +decide [basicDoubleCoset, -coe_units_inv, ← map_inv, diagonal_apply, apply_ite, hϖ,
    ite_apply]

/-- For a uniformiser ϖ of E_w and a set s of indices, the kernel of the reduction modulo w of
the diagonal matrix with ϖ on s and 1 elsewhere has dimension #s. -/
lemma finrank_residueKer_diagGL (hϖ : v ϖ.val = exp (-1)) (s : Finset n) :
    finrank (ResField w) (residueKer (diagGL fun i : n ↦ if i ∈ s then ϖ else 1).val) = #s := by
  classical
  -- The reduction is diagonal with `0` on `s` and `1` off `s`, so its rank is `#sᶜ`.
  rw [residueKer, ← card_sub_rank_eq_finrank_ker]
  simp +decide [apply_ite, hϖ, ite_apply, rank_diagonal, ← card_compl]

/-- The set `New.basicDoubleCoset` n w j is stable under multiplication on both sides by elements
of GL_n(O_w) = `New.localIntGL` n w. -/
lemma mul_mul_mem_basicDoubleCoset (hg : g ∈ basicDoubleCoset n w j) {k k' : GL n (LocField w)}
    (hk : k ∈ localIntGL n w) (hk' : k' ∈ localIntGL n w) :
    k * g * k' ∈ basicDoubleCoset n w j := by
  obtain ⟨hg_int, hg_inv, hg_det⟩ := hg
  refine ⟨v_matrix_mul_le (v_matrix_mul_le hk.isIntMatrix hg_int) hk'.isIntMatrix,
    v_matrix_mul_le hk'.isIntMatrix_inv (v_matrix_mul_le hg_inv hk.isIntMatrix_inv), ?_⟩
  -- The determinants of `k` and `k'` have valuation `1`.
  simp [(mem_intGL_iff_det.mp hk).right, (mem_intGL_iff_det.mp hk').right, hg_det]

/-- For g in the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) and a matrix z over E_w with n
columns, z g⁻¹ is integral if and only if z is integral and the kernel of g mod w lies in
that of z mod w. -/
lemma v_mul_inv_le_one_iff (hg : g ∈ basicDoubleCoset n w j) :
    (∀ (a : m) (b : n), v ((z * g⁻¹.val) a b) ≤ 1) ↔
      (∀ (a : m) (b : n), v (z a b) ≤ 1) ∧ residueKer g.val ≤ residueKer z := by
  -- One direction multiplies `z g⁻¹` by `g`, the other multiplies `z` by the integral matrix
  -- `ϖ g⁻¹`, whose columns reduce into the kernel of `g` mod `w`.
  obtain ⟨hg_int, hg_inv, -⟩ := hg
  constructor
  · -- Write `z = (z g⁻¹) g` as a product of integral matrices, and reduce.
    intro h_int
    refine ⟨by simpa using v_matrix_mul_le h_int hg_int, fun x hx ↦ ?_⟩
    have h_red : z.map residueOrZero =
        (z * g⁻¹.val).map residueOrZero * g.val.map residueOrZero := by
      simpa using map_residueOrZero_mul h_int hg_int
    have hx_zero : g.val.map residueOrZero *ᵥ x = 0 := by simpa using hx
    rw [LinearMap.mem_ker, mulVecLin_apply, h_red, ← mulVec_mulVec, hx_zero, mulVec_zero]
  · -- The matrix `y = ϖ g⁻¹` is integral and `g y = ϖ` reduces to `0`, so the columns of the
    -- reduction of `y` lie in `residueKer g ≤ residueKer z`. Hence `z y` reduces to `0`, and
    -- dividing its entries by `ϖ` leaves the entries of `z g⁻¹` integral.
    rintro ⟨hz, h_ker⟩ a b
    set y : Matrix n n (LocField w) := (uniformizer w).val • g⁻¹.val with hy_def
    have hy (i j : n) : v (y i j) ≤ 1 := by simpa [hy_def, field] using hg_inv i j
    have h_col : (y.map residueOrZero)ᵀ b ∈ residueKer g.val :=
      calc (g.val.map residueOrZero * y.map residueOrZero)ᵀ b
        _ = ((g.val * y).map residueOrZero)ᵀ b := by rw [map_residueOrZero_mul hg_int hy]
        _ = 0 := by simp [hy_def, funext_iff, one_apply, apply_ite v, ite_eq_iff]
    have h_zero : residueOrZero ((z * y) a b) = 0 :=
      calc (z * y).map residueOrZero a b
        _ = (z.map residueOrZero * y.map residueOrZero) a b := by rw [map_residueOrZero_mul hz hy]
        _ = 0 := congrFun (h_ker h_col) a
    have h_lt : v ((z * y) a b) < 1 :=
      (residueOrZero_eq_zero_iff_lt (v_matrix_mul_le hz hy a b)).mp h_zero
    have h_entry : (z * g⁻¹.val) a b = (uniformizer w).val⁻¹ * (z * y) a b := by
      simp [hy_def, Matrix.mul_smul]
    rw [h_entry]
    exact v_uniformizer_inv_mul_le_one_iff.mpr h_lt

/-- For g in `New.basicDoubleCoset` n w j and g' in `New.basicDoubleCoset` n w i, the element
g g'⁻¹ lies in GL_n(O_w) if and only if g and g' have the same kernel mod w. -/
lemma mul_inv_mem_localIntGL_iff (hg : g ∈ basicDoubleCoset n w j)
    (hg' : g' ∈ basicDoubleCoset n w i) :
    g * g'⁻¹ ∈ localIntGL n w ↔ residueKer g.val = residueKer g'.val := by
  -- Apply `v_mul_inv_le_one_iff` to `g * g'⁻¹` and to its inverse `g' * g⁻¹`.
  have h_left : (∀ a b : n, v ((g.val * g'⁻¹.val) a b) ≤ 1) ↔
      residueKer g'.val ≤ residueKer g.val := by
    simpa [show ∀ a b : n, v (g.val a b) ≤ 1 from hg.left] using
      v_mul_inv_le_one_iff hg' (z := g.val)
  have h_right : (∀ a b : n, v ((g'.val * g⁻¹.val) a b) ≤ 1) ↔
      residueKer g.val ≤ residueKer g'.val := by
    simpa [show ∀ a b : n, v (g'.val a b) ≤ 1 from hg'.left] using
      v_mul_inv_le_one_iff hg (z := g'.val)
  -- Entries in the local integers are those of valuation at most `1`. `coe_units_inv` is left out
  -- so that `h_left` and `h_right` apply as stated.
  simp [mem_intGL, mem_LocInt, -coe_units_inv, h_left, h_right, le_antisymm_iff, and_comm]

/-- Let g lie in `New.basicDoubleCoset` n w j and let U have the same dimension as the kernel of g
mod w. Then some k in the same double coset has kernel U mod w and lies in g GL_n(O_w). -/
lemma exists_residueKer_eq_and_inv_mul_mem_localIntGL (hg : g ∈ basicDoubleCoset n w j)
    (h_finrank : finrank (ResField w) (residueKer g.val) = finrank (ResField w) U) :
    ∃ k ∈ basicDoubleCoset n w j, residueKer k.val = U ∧ k⁻¹ * g ∈ localIntGL n w := by
  -- Take an automorphism `e` of `k_w ^ n` that maps `U` onto `residueKer g`, and lift it to
  -- `l ∈ localIntGL n w`. The element sought is `g * l`.
  obtain ⟨e, he⟩ : ∃ e : (n → ResField w) ≃ₗ[ResField w] (n → ResField w),
      ∀ x : U, (LinearEquiv.ofFinrankEq U (residueKer g.val) h_finrank.symm x : n → ResField w) =
        e x :=
    U.exists_linearEquiv_restrict_eq _
  obtain ⟨l, hl⟩ : ∃ l : localIntGL n w, GeneralLinearGroup.toLin (reduceGL l) = .ofLinearEquiv e :=
    GeneralLinearGroup.toLin.surjective.comp reduceGL_surjective _
  have h_red : ((l : GL n (LocField w)).val.map residueOrZero).mulVecLin = e := by
    -- The entries of `l` are integral, so `residueOrZero` reduces them as `reduceGL` does.
    refine Eq.trans (congrArg mulVecLin ?_) (congrArg Units.val hl)
    ext i j
    exact residueOrZero_coe ⟨(l : GL n (LocField w)) i j, l.property.isIntMatrix i j⟩
  -- `U` lies in the preimage of `residueKer g` under `e` and has the same dimension.
  have h_comap : U = (residueKer g.val).comap e.toLinearMap := by
    refine U.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_
    · rw [Submodule.mem_comap, LinearEquiv.coe_coe, ← he ⟨x, hx⟩]
      exact Submodule.coe_mem _
    · rw [← h_finrank, (e.ofSubmodule' _).finrank_eq]
  have hg_int : ∀ a b : n, v (g.val a b) ≤ 1 := hg.1
  have h_mem : g * l ∈ basicDoubleCoset n w j := by
    simpa using mul_mul_mem_basicDoubleCoset hg (one_mem (localIntGL n w)) l.property
  refine ⟨g * l, h_mem, ?_, by simp⟩
  -- Reduction is multiplicative, so `residueKer (g * l)` is that same preimage.
  rw [residueKer, Units.val_mul, map_residueOrZero_mul hg_int l.property.isIntMatrix, mulVecLin_mul,
    h_red, h_comap, LinearMap.ker_comp]

omit [DecidableEq n] in
lemma exists_card_eq_finrank : ∃ s : Finset n, #s = finrank (ResField w) U := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (U.finrank_le.trans_eq (finrank_pi _))
  exact ⟨s, hs⟩

/-- Every subspace U of k_w^n is the kernel of the reduction modulo w of some element of
`New.basicDoubleCoset` n w j with j = dim U. -/
lemma exists_mem_basicDoubleCoset_residueKer_eq :
    ∃ k ∈ basicDoubleCoset n w (finrank (ResField w) U), residueKer k.val = U := by
  -- Start from the diagonal matrix with `ϖ` on a set `s` of `dim U` indices, and move the kernel
  -- of its reduction onto `U` by `exists_residueKer_eq_and_inv_mul_mem_localIntGL`.
  obtain ⟨s, hs⟩ := exists_card_eq_finrank U
  let d : GL n (LocField w) := diagGL fun i : n ↦ if i ∈ s then uniformizer w else 1
  have hd_mem : d ∈ basicDoubleCoset n w (finrank (ResField w) U) := by
    simpa [d, hs] using diagGL_ite_mem_basicDoubleCoset (v_uniformizer w) s
  have hd_finrank : finrank (ResField w) (residueKer d.val) = finrank (ResField w) U :=
    (finrank_residueKer_diagGL (v_uniformizer w) s).trans hs
  obtain ⟨k, hk_mem, hk_ker, -⟩ :=
    exists_residueKer_eq_and_inv_mul_mem_localIntGL U hd_mem hd_finrank
  exact ⟨k, hk_mem, hk_ker⟩

/-- For a subspace U of k_w^n (k_w the residue field at w), a chosen element of the double coset
`New.basicDoubleCoset` n w j of diag(ϖ 1_j, 1), j = dim U, whose reduction modulo w has kernel U.
As U runs over the subspaces of dimension j, these elements represent the cosets K g in that
double coset, K = GL_n(O_w). -/
def basicCosetRep : GL n (LocField w) :=
  (exists_mem_basicDoubleCoset_residueKer_eq U).choose

lemma basicCosetRep_mem_basicDoubleCoset :
    basicCosetRep U ∈ basicDoubleCoset n w (finrank (ResField w) U) :=
  (exists_mem_basicDoubleCoset_residueKer_eq U).choose_spec.left

lemma residueKer_basicCosetRep : residueKer (basicCosetRep U).val = U :=
  (exists_mem_basicDoubleCoset_residueKer_eq U).choose_spec.right

/-- For g in `New.basicDoubleCoset` n w j, the kernel of the reduction of g modulo w has
dimension j. -/
lemma finrank_residueKer (hg : g ∈ basicDoubleCoset n w j) :
    finrank (ResField w) (residueKer g.val) = j := by
  -- `g` and `basicCosetRep (residueKer g)` have the same kernel, so they differ by an element of
  -- `localIntGL n w` and their determinants have the same order.
  have h_mem : basicCosetRep (residueKer g.val) ∈
      basicDoubleCoset n w (finrank (ResField w) (residueKer g.val)) :=
    basicCosetRep_mem_basicDoubleCoset (residueKer g.val)
  have h_Kw : basicCosetRep (residueKer g.val) * g⁻¹ ∈ localIntGL n w :=
    (mul_inv_mem_localIntGL_iff h_mem hg).mpr (residueKer_basicCosetRep _)
  have h_det : v (basicCosetRep (residueKer g.val) * g⁻¹).val.det = 1 :=
    (mem_intGL_iff_det.mp h_Kw).right
  obtain ⟨-, -, h_det_rep⟩ := h_mem
  obtain ⟨-, -, hg_det⟩ := hg
  simpa [h_det_rep, hg_det, inv_mul_eq_one₀] using h_det

/-- For every g in the set `New.basicDoubleCoset` of index j, that set is the double coset GL_n(O_w)
g GL_n(O_w). -/
lemma basicDoubleCoset_eq (hg : g ∈ basicDoubleCoset n w j) :
    basicDoubleCoset n w j = doubleCoset g (localIntGL n w) (localIntGL n w) := by
  ext x
  rw [mem_doubleCoset]
  constructor
  · -- The kernels of the reductions of `g` and `x` both have dimension `j`. Choose `y` in the coset
    -- `x localIntGL` with the same kernel as `g`; then `y g⁻¹ ∈ localIntGL`.
    intro hx
    obtain ⟨y, hy, h_ker, h_coset⟩ := exists_residueKer_eq_and_inv_mul_mem_localIntGL
      (residueKer g.val) hx (by rw [finrank_residueKer hg, finrank_residueKer hx])
    exact ⟨y * g⁻¹, (mul_inv_mem_localIntGL_iff hy hg).mpr h_ker, y⁻¹ * x, h_coset, by group⟩
  · rintro ⟨k, hk, k', hk', rfl⟩
    exact mul_mul_mem_basicDoubleCoset hg hk hk'

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

/-- The indicator function of `New.basicDoubleCoset` n w j is invariant on both sides under
K = GL_n(O_w) and is nonzero on finitely many cosets g K (`New.IsHeckeFunction`). -/
@[simp]
lemma isHeckeFunction_basicDoubleCoset (j : ℕ) :
    IsHeckeFunction (localIntGL n w) ((basicDoubleCoset n w j).indicator
      (1 : GL n (LocField w) → A)) := by
  obtain h_empty | ⟨g, hg⟩ := (basicDoubleCoset n w j).eq_empty_or_nonempty
  · simp [h_empty, IsHeckeFunction, HasFiniteCosets]
  · rw [basicDoubleCoset_eq hg]
    exact isHeckeFunction_doubleCoset (isOpen_localIntGL w) g

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights, Hecke polynomials, eigenforms and the filter of most Frobenii

The automorphic side concerns functions `f` on the finite adelic points `New.Gf E n` of the definite
unitary group, with values in a complex vector space, under right translation `New.rightRegular`. At
a split place `w` (one with `star w ≠ w`), `GL n (E_w)` acts through `New.ofSplitPlace`, and
`q = New.FinPlace.q w` is the order of the residue field. We define weights and their jumps, Hecke
polynomials built from the eigenvalues of the Hecke operators `New.heckeSplit`, and eigenforms.

## Main definitions and results

* `New.Weight`, `New.jumps`: weights, and the multiset of integers attached to an embedding.
* `New.heckePoly`, `New.HasHeckePolyAt`: the polynomial made from the eigenvalues of the Hecke
  operators `New.heckeSplit`, and the statement that `f` is spherical at `w` with this polynomial.
* `New.IsEigenform`, `New.IsSphericalOff`: eigenforms at almost all places of prime norm, and at all
  split places outside a finite set and its conjugate.
* `New.HasHeckePolyAt.isMonicOfDegree`: the Hecke polynomial of a nonzero spherical eigenvector
  (`New.HasHeckePolyAt`) of rank `n` is monic of degree `n`.
* `New.mostFrobenii`: the filter. `New.mostFrobeniiAt` adds that the Frobenius element `frob` tends
  to `g`.
* `New.dense_of_mostFrobenii`: a property of most Frobenius elements holds on a dense set; hence the
  filters `New.mostFrobeniiAt` are not trivial.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.stdLevel`: The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the
  stabiliser of the standard lattice Ô^n.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility` and
`Lib.ClassField.Global.Chebotarev` for sources.
-/

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

section FormDefs

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Function _root_.Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

/-- For natural numbers q, N and a sequence t in a commutative ring, the polynomial Σ_{j=0}^{N}
(−1)^j q^{j(j−1)/2} t_j X^{N−j}. -/
def heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((-1) ^ j * q ^ j.choose 2 * t j) * X ^ (N - j)

end New

end FormDefs

/-!
## Coefficients and monicity of Hecke polynomials; distinct jumps

* `New.coeff_heckePoly`: the coefficients of
  `New.heckePoly q N t = ∑ j, (-1) ^ j q ^ (j choose 2) t j X ^ (N - j)`.
-/

section HeckePolyMonic

open _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset

variable {E n : Type} {M : Type} [Field E] [New.CMType E] [Fintype n]

/-- The coefficient of `X ^ j` in `heckePoly q N t` is
`(-1) ^ (N - j) q ^ (N - j choose 2) t (N - j)` for `j ≤ N`, and `0` otherwise. -/
@[simp]
lemma New.coeff_heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) (j : ℕ) :
    (heckePoly q N t).coeff j =
      (if j ≤ N then (-1) ^ (N - j) * q ^ (N - j).choose 2 else 0 : ℤ) * t (N - j) := by
  rw [heckePoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  push_cast
  -- Only the term of index `N - j` can have degree `j`.
  grind [sum_eq_single (N - j)]

end HeckePolyMonic

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Lib.Cyclotomic.OddSha`, `Lib.ClassField.Global.CMSplittingCharacters`,
`Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-! ### Valuation, places and complex conjugation -/

/-- A chosen complex conjugation `c` in Gal(Ω/ℚ). -/
def cmConj : Gal(Ω/ℚ) := (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### The theta functional of the standard space -/

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

namespace Space

/-! ### The choice of the theta functional of `V` -/

/-! ### Local operators -/

/-- For a matrix i over E and spaces V, V' with adelic frames x, x', the adelic matrix x⁻¹ i x'. -/
def ratMap (V' : Space E n' s') (i : Matrix n n' E) : Matrix n n' (𝔸 E) :=
  V.x⁻¹.val * i.map (toAdele (E := E)) * V'.x.val

end Space

end New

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


